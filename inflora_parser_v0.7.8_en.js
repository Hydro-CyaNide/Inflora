/* ============================================================
   Inflora v0.7.8 — syntactic parser
   Tokenizer + recursive-descent parser + AST + errors + logical-form rendering (sugar expanded to core).
   API:  InfloraParser.parse(text) / parseTerm(text) / logic(ast) / tokenize(text) / format(ast)
   Convention: greedy + bracket grouping; item/formula ambiguity is resolved with ( ) or ki…lo.
   ============================================================ */

/* Inflora v0.7.8 parser — tokenizer + recursive-descent + AST */
(function (global) {
  "use strict";
  var SMALL_N = 8;        // cardinality <= this value is expanded into witness form
  var MAX_SAFE_N = 9007199254740991; // above the safe-integer limit is treated as a guard
  var FUNC = new Set(("ta te ti to ma me mu mo pa po pe pi no ni "+
    "na ne le si la li lu su se ko ku fi fa ka tu ki lo mi ke fe "+
    "ha he ho wa we ya ye so du da de sa nu di do fo pu fu yu wi").split(/\s+/).filter(Boolean));
  var VAR_HEAD = new Set(["ta","te","ti","to"]);
  var VHEAD = new Set(["ta","te","ti","to","ne","fe"]);
  // pragmatic axes (Plan A, 11 particles): force / evidence / measure / information structure (info-structure wa/we are item markers, not in this table)
  var FORCE = new Set(["ha","he","ho"]);              // force: directive/commissive/question (assertion = unmarked)
  var EPIST = new Set();                    // measure: probable/perhaps (certain = unmarked)
  var EVID  = new Set();         // evidence: witnessed/hearsay/inferred/assumed
  // numerals: even=b/odd=g (10–19 use v/r), vowels a e i o u = rank 0,2,4,6,8 => value = vowel base + (g/r?+1)
  var DIGITS = {ba:0,ga:1,be:2,ge:3,bi:4,gi:5,bo:6,go:7,bu:8,gu:9,
                va:10,ra:11,ve:12,re:13,vi:14,ri:15,vo:16,ro:17,vu:18,ru:19};
  var ONSET="pbtdkgfvszywhmnlr", CODA="ptknmlrsf", VOW="aeiou";
  var RE_CVC=new RegExp("^["+ONSET+"]["+VOW+"]["+CODA+"]$");
  var RE_CV =new RegExp("^(["+ONSET+"])["+VOW+"]$");

  function classify(w){
    if(w==="o") return {cls:"phatic_head",kind:"o"};
    if({ah:1,eh:1,uh:1,ih:1,oh:1,mh:1}[w]) return {cls:"interj",kind:w};
    if(/^h([aeiou]h)+$/.test(w)) return {cls:"interj",kind:w};
    if(w==="en")  return {cls:"special",kind:"en"};
    if(w==="len") return {cls:"special",kind:"len"};
    if(w==="l'")  return {cls:"special",kind:"l'"};
    if(w==="yo")  return {cls:"nummark",kind:"yo"};
    if(RE_CVC.test(w)) return {cls:"real"};
    var m=RE_CV.exec(w);
    if(m){
      var on=m[1];
      if("bgvr".indexOf(on)>=0) return {cls:"num"};
      if(on==="z") return {cls:"nummark",kind:w};
      if(FUNC.has(w)) return {cls:"func",kind:w};
      return {cls:"unknown",why:"CV but not a function word"};
    }
    if(/^[a-z][a-z'\-]{1,}$/.test(w)) return {cls:"real", loan:true};
    return {cls:"unknown",why:"unrecognizable word shape"};
  }

  function tokenize(text){
    var tokens=[], i=0, n=text.length, pos=0;
    function sp(c){ return /\s/.test(c); }
    while(i<n){
      var ch=text[i];
      if(sp(ch)){ i++; continue; }
      if(ch==="("||ch===")"){ tokens.push({raw:ch,cls:ch==="("?"lparen":"rparen",pos:pos++}); i++; continue; }
      var s0=i;
      while(i<n && !sp(text[i]) && text[i]!=="(" && text[i]!==")") i++;
      var w=text.slice(s0,i);
      if(w==="yu" && !(tokens.length && tokens[tokens.length-1].raw==="o")){
        var j=i; while(j<n && sp(text[j])) j++;
        var d0=j; while(j<n && !sp(text[j])) j++;
        var delim = j>d0 ? text.slice(d0,j) : "";
        if(!delim){ tokens.push({raw:"",cls:"rawquote",unterminated:true,pos:pos++}); i=j; continue; }
        var bodyStart=j, found=-1, k=j, dl=delim.length;
        while(k<n){
          var idx=text.indexOf(delim,k);
          if(idx<0) break;
          var beforeOk = idx===0 || sp(text[idx-1]);
          var afterOk  = idx+dl>=n || sp(text[idx+dl]);
          if(beforeOk && afterOk){ found=idx; break; }
          k=idx+dl;
        }
        if(found<0){
          var body=text.slice(bodyStart).replace(/^\s+/,"");
          tokens.push({raw:body,cls:"rawquote",delimiter:delim,unterminated:true,pos:pos++});
          i=n; continue;
        }
        var body2=text.slice(bodyStart,found).replace(/^\s+/,"").replace(/\s+$/,"");
        tokens.push({raw:body2,cls:"rawquote",delimiter:delim,unterminated:false,pos:pos++});
        i=found+dl; continue;
      }
      var c=classify(w); tokens.push({raw:w,cls:c.cls,kind:c.kind,loan:c.loan,why:c.why,pos:pos++});
    }
    return tokens;
  }

  function ParseError(msg,tok,index){ this.name="ParseError"; this.message=msg; this.tok=tok; this.index=index; }
  ParseError.prototype=Object.create(Error.prototype);

  function canStartT(t){
    if(!t) return false;
    if(t.cls==="rawquote") return true;
    if(t.cls==="nummark") return t.kind==="zi";
    if(t.cls==="special") return t.kind==="en"||t.kind==="len"||t.kind==="l'";
    if(t.cls==="func") return ["na","ta","te","ti","to","ne","si","mo","ko","ni","pu",
      "le","ku","su","se","tu","sa","fe","da","ya","ye","di"].indexOf(t.kind)>=0;
    return false;
  }
  function isVarHead(t){ return t && t.cls==="func" && VHEAD.has(t.kind); }

  function Parser(toks){ this.toks=toks; this.i=0; this.bound={}; }
  Parser.prototype.peek=function(k){ return this.toks[this.i+(k||0)]; };
  Parser.prototype.eof=function(){ return this.i>=this.toks.length; };
  Parser.prototype.next=function(){ return this.toks[this.i++]; };
  Parser.prototype.err=function(msg){
    var t=this.peek();
    throw new ParseError(msg+(t?(" @ '"+t.raw+"' (symbol "+(t.pos+1)+")"):" @ end of input"), t, this.i);
  };
  Parser.prototype.expect=function(kind){
    var t=this.peek();
    if(!t||!(t.cls==="func"&&t.kind===kind)) this.err("expected '"+kind+"'");
    return this.next();
  };
  Parser.prototype.expectRP=function(){
    var t=this.peek(); if(!t||t.cls!=="rparen") this.err("expected ')'"); return this.next();
  };
  Parser.prototype.closeBracket=function(kind){
    var t=this.peek();
    if(t && t.cls==="func" && t.kind===kind){ this.next(); return true; }
    if(!t){ return false; }
    this.err("expected '"+kind+"'");
  };
  Parser.prototype.isFunc=function(k){var t=this.peek();return t&&t.cls==="func"&&t.kind===k;};
  Parser.prototype.isNum=function(){var t=this.peek();return t&&t.cls==="num";};
  Parser.prototype.isReal=function(){var t=this.peek();return t&&t.cls==="real";};
  Parser.prototype.isLP=function(){var t=this.peek();return t&&t.cls==="lparen";};

  Parser.prototype.parseText=function(){
    var items=[];
    while(!this.eof()){
      var t=this.peek();
      if(t.cls==="nummark"&&t.kind==="zu"){
        this.err('the zu base extension is not enabled; this parser uses decimal');
      }
      if(t.cls==="func"&&t.kind==="wa"){ this.next(); items.push({type:"Domain",d:this.parseDomain()}); continue; }
      if(t.cls==="func"&&t.kind==="wi"){ this.next(); items.push({type:"Profile",name:"dynamic"}); continue; }
      if(t.cls==="phatic_head"){
        this.next(); var nt=this.peek(); var YV=["ya","ye","yo","yu","wa","we","wi","wo"];
        if(!nt||YV.indexOf(nt.raw)<0) this.err("o must be followed by yV/wV (ya ye yo yu wa we wi wo)");
        this.next(); items.push({type:"Phatic",yv:nt.raw}); continue;
      }
      if(t.cls==="interj"){ this.next(); items.push({type:"Interj",kind:t.kind}); continue; }
      var item=this.parseF();
      if(this.isFunc("ke")){
        this.next();
        var rel=this.parseR();
        var other=this.parseF();
        item={type:"Annot",side:{type:"Pred",r:rel,args:[item,other]},f:item,postfix:true};
      }
      items.push(item);
    }
    return {type:"Text",items:items};
  };

  Parser.prototype.parseF=function(){
    var t=this.peek();
    if(!t) this.err("expected a formula F");
    if(t.cls==="lparen"){ this.next(); var gg=this.parseWithKoBoundary(false,this.parseF); this.expectRP(); return gg; }
    if(t.cls==="special" && t.kind==="en"){ this.next(); var enm=this.parseName(); var ena=this.parseTstar(); return {type:"EnApply",name:enm,args:ena}; }
    if(t.cls==="func"){
      switch(t.kind){
        case "fi": this.next(); return {type:"True"};
        case "fa": this.next(); return {type:"False"};
        case "no": this.next(); return {type:"Not",f:this.parseF()};
        case "pa": case "po": case "pe": case "pi":
          this.next(); return {type:"Conn",op:t.kind,a:this.parseF(),b:this.parseF()};
        case "ma": case "me": case "mu":
          this.next(); var _qa=this.parseQuantArg(); return {type:"Quant",op:t.kind,v:_qa.v,f:_qa.f};
        case "li": case "la": case "lu":
          this.next(); return {type:"Rel",op:t.kind,a:this.parseT(),b:this.parseT()};
        case "ka": return this.parseKa();
        case "ki": this.next(); var fin=this.parseWithKoBoundary(false,this.parseF); this.closeBracket("lo"); return {type:"Group",f:fin};
        case "ke": {
          this.next(); var start=this.i, cut=-1, depth=0;
          for(var qi=this.i;qi<this.toks.length-1;qi++){
            var qt=this.toks[qi];
            if(qt.cls==="lparen") depth++;
            else if(qt.cls==="rparen") depth--;
            else if(depth===0 && qt.cls==="func"&&qt.kind==="ko"&&this.toks[qi+1].cls==="func"&&this.toks[qi+1].kind==="we"){cut=qi;break;}
          }
          if(cut>=0){
            var mainP=new Parser(this.toks.slice(cut+2)); mainP.bound=this.bound; var _proj=mainP.parseF();
            var projected=this.toks.slice(cut+2,cut+2+mainP.i);
            var sideP=new Parser(this.toks.slice(start,cut).concat([{raw:"ko",cls:"func",kind:"ko",pos:0}],projected)); sideP.bound=this.bound;
            var _side=sideP.parseF(); this.i=cut+2+mainP.i; return {type:"Annot",side:_side,f:_proj};
          }
          var _side2=this.parseF(); return {type:"Annot",side:_side2,f:this.parseF()};
        }
        case "de": this.next(); return {type:"Distribute",v:this.parseV(),t:this.parseT(),f:this.parseF()};
        case "di": { this.next(); var _df=[]; while(!this.isFunc("do") && !this.eof()){ _df.push(this.parseWithKoBoundary(false,this.parseF)); } if(this.isFunc("do")) this.next(); if(!_df.length) this.err("di…do cannot be empty"); return {type:"DiF", items:_df}; }
        case "nu": this.next(); var _n=this.parseN(); var _na=this.parseQuantArg(); return {type:"AtLeast",n:_n,v:_na.v,f:_na.f};
        case "fe": this.next(); return {type:"UnivApply",t:this.parseT()};
        case "mi": return this.parseWithKoBoundary(false,this.parsePu);
        case "du": this.next(); return {type:"Dup", f:this.parseF()};
        case "so": this.next(); return {type:"Reset", f:this.parseF()};
        default: break;
      }
      if(t.kind==="we"){ this.next(); return {type:"Project",f:this.parseF()}; }
      if(["ha","he","ho"].indexOf(t.kind)>=0){
        this.next();
        return {type:"Pragma",tag:t.kind,f:this.parseF()};
      }
      if(VAR_HEAD.has(t.kind)||t.kind==="ne"){ var _pv=this.parseV();  return {type:"PredV",v:_pv,args:[]}; }
      this.err("this function word cannot start formula F: '"+t.kind+"' (for subject-fronting use mi … lo)");
    }
    if(t.cls==="num"){
      var n=this.parseN();
      if(this.isFunc("si")){ this.next(); return {type:"NumQuant",n:n,form:"si",v:this.parseV(),f:this.parseF()}; }
      var _nn=this.parseQuantArg(); return {type:"NumQuant",n:n,form:"plain",v:_nn.v,f:_nn.f};
    }
    if(t.cls==="real") return this.buildPred(this.parseR(),this.parseTstar());
    this.err("unparsable formula start: '"+t.raw+"' (for subject-fronting use mi … lo)");
  };

  Parser.prototype.parseKa=function(){
    this.expect("ka");
    var a=this.tryTerm(); if(!a) a={type:"Ko",f:this.parseF(),auto:true};
    var b=this.tryTerm(); if(!b) b={type:"Ko",f:this.parseF(),auto:true};
    return {type:"Ka",a:a,b:b};
  };
  Parser.prototype.tryTerm=function(){ var s=this.i; try{return this.parseT();}catch(e){this.i=s;return null;} };

  // quantifier argument: an explicit variable V is required (no omitted-variable form)
  Parser.prototype.parseQuantArg=function(){
    var t=this.peek();
    if(t && t.cls==="func" && (VAR_HEAD.has(t.kind)||t.kind==="ne"||t.kind==="fe")){
      var v=this.parseV(); var _k=varKey(v); var _prev=this.bound[_k]; this.bound[_k]=true; var _f=this.parseF(); if(_prev===undefined) delete this.bound[_k]; else this.bound[_k]=_prev; return {v:v, f:_f};
    }
    this.err("a quantifier/numeral needs an explicit variable V (e.g. bi ta som ta | ma ta pe pop ta kom ta le bam)");
  };

  Parser.prototype.parseWithKoBoundary=function(stop, read){
    var previous=this.stopAtKo;
    this.stopAtKo=stop;
    try { return read.call(this); }
    finally { this.stopAtKo=previous; }
  };

  Parser.prototype.parseTstar=function(){
    var args=[]; while(canStartT(this.peek()) && !(this.stopAtKo && this.isFunc("ko"))) args.push(this.parseT());
    if(this.isFunc("fo")){ this.next(); }
    return args;
  };
  Parser.prototype.buildPred=function(R,args){
    var di=-1,cnt=0;
    for(var i=0;i<args.length;i++){ if(args[i]&&args[i].type==="Ko"&&args[i].f&&args[i].f.type==="DiF"){di=i;cnt++;} }
    if(cnt===1){ var items=args[di].f.items; var parts=items.map(function(it){ var na=args.slice(); na[di]={type:"Ko",f:it}; return {type:"Pred",r:R,args:na}; }); return parts.length===1?parts[0]:{type:"And",parts:parts}; }
    return {type:"Pred", r:R, args:args};
  };

  Parser.prototype.parseV=function(){
    var t=this.peek();
    if(!t) this.err("expected variable V");
    if(t.cls==="func"){
      if(VAR_HEAD.has(t.kind)){ this.next(); return {type:"Var",name:t.kind}; }
      if(t.kind==="ne"){ this.next(); return {type:"VarName",r:this.parseR()}; }
      if(t.kind==="fe"){ this.next(); var ord=null; if(this.isNum()) ord=this.parseN(); return {type:"RankVar",ord:ord,v:this.parseV()}; }
    }
    this.err("expected variable V, got '"+t.raw+"'");
  };

  Parser.prototype.parseR=function(){ if(!this.isReal()) this.err("expected content word R"); return {type:"R",name:this.next().raw}; };

  Parser.prototype.parseT=function(){
    var t=this.peek();
    if(!t) this.err("expected an item T");
    if(t.cls==="rawquote"){ if(t.unterminated) this.err("unterminated plain-text quotation: the boundary word after yu never appeared"); return {type:"RawQuote",text:this.next().raw,delimiter:t.delimiter}; }
    if(t.cls==="lparen"){ this.next(); var g=this.parseT(); this.expectRP(); return g; }
    if(t.cls==="nummark" && t.kind==="zi"){ this.next(); var _zn=this.natural(this.parseNum(),1); if(!_zn||_zn.value<1) this.err("ordinal must be >=1 (zi ba is illegal)"); var _zr=this.isReal()?this.parseR():null; return {type:"Ord",num:_zn,r:_zr}; }
    if(t.cls==="func" && t.kind==="pu"){
      this.next(); var qfs=[], implicit=false;
      var localDomains=[]; while(!this.eof() && !this.isFunc("fu")){ if(this.isFunc("wa")){ this.next(); localDomains.push(this.parseDomain()); } else qfs.push(this.parseWithKoBoundary(false,this.parseF)); }
      if(!qfs.length) this.err("pu needs at least one formula");
      if(this.isFunc("fu")) this.next(); else implicit=true;
      return {type:"QuoteStruct",fs:qfs,implicit:implicit,localDomain:true,domains:localDomains};
    }
    if(t.cls==="special"){
      if(t.kind==="en"){ this.next(); return {type:"En",name:this.parseName()}; }
      if(t.kind==="len"||t.kind==="l'"){ this.next(); return {type:"Len",name:this.parseName()}; }
    }
    if(t.cls==="func"){
      switch(t.kind){
        case "ya": case "ye": this.next(); return {type:"Mark",tag:t.kind,term:this.parseT()};
        case "ta": case "te": case "ti": case "to": this.next(); return {type:"Var",name:t.kind};
        case "ne": this.next(); return {type:"VarName",r:this.parseR()};
        case "mo": this.next(); return {type:"Mo"};
        case "na": this.next(); if(this.isReal()) return {type:"Na",r:this.parseR()}; return {type:"Na",term:this.parseT()};
        case "ko": {
          this.next();
          // A following ko starts a sibling argument. Explicitly bounded
          // formulas own their contents and consume their own closing token.
          return {type:"Ko", f:this.parseWithKoBoundary(true, this.parseF)};
        }
        case "ni": this.next(); return {type:"Ni",neg:this.parseR(),head:this.parseR(),args:this.parseTstar()};
        case "di": { this.next(); var items=[]; while(!(this.peek() && this.peek().cls==="func" && this.peek().kind==="do")){ if(this.eof()) break; if(this.peek().kind==="di") this.err("lists cannot nest directly; di…do is a flat item group - use a si set to group"); items.push(this.parseT()); } if(this.isFunc("do")) this.next(); if(items.length===0) this.err("list cannot be empty"); return {type:"List", items:items}; }
        case "le": return this.parseLeSa("le");
        case "si": return this.parseSi();
        case "ku": this.next(); return {type:"Ku",a:this.parseT(),b:this.parseT()};
        case "su": this.next(); return {type:"Su",a:this.parseT(),b:this.parseT()};
        case "se": this.next(); return {type:"Se",a:this.parseT(),b:this.parseT()};
        case "tu": this.next(); return {type:"Tu"};
        case "sa": this.next(); var sn=null,satl=false; if(this.isFunc("nu")){ this.next(); satl=true; sn=this.parseN(); } else if(this.isNum()){ sn=this.parseN(); } var sar=this.parseR(); var sacl=this.collectTuClauses(); return {type:"Grp",det:"sa",num:sn,atleast:satl,r:sar,clause:sacl};
        case "fe": this.next(); var ord2=null; if(this.isNum()) ord2=this.parseN(); return {type:"FeTerm",ord:ord2};
        case "da": this.next(); var dn=null; if(this.isNum()) dn=this.natural(this.parseNum(),1); return {type:"Da",n:dn};
        default: break;
      }
    }
    this.err("this word cannot start item T: '"+t.raw+"'");
  };

  Parser.prototype.parseLeSa=function(kind){
    this.expect(kind);
    if(kind==="le" && (this.isNum() || (this.peek()&&this.peek().kind==="za"))){ var ln=this.parseNum(); if(this.isReal()) this.natural(ln); if(this.isReal()) return {type:"Grp",det:"le",num:ln,r:this.parseR()}; return {type:"LeNum",num:ln}; }
    { var t2=this.peek(); if(kind==="le" && t2 && t2.cls==="special" && t2.kind==="en"){ this.next(); return {type:"Len",name:this.parseName()}; } }
    if(!this.isReal()) this.err("'"+kind+"' requires a content word R or a numeral");
    var r=this.parseR();
    var clause=this.collectTuClauses();
    if(clause){ return {type:"RelClause",head:kind,r:r,clause:clause}; }
    return {type:"Le",r:r};
  };

  Parser.prototype.parseSi=function(){
    this.expect("si");
    if(isVarHead(this.peek())) return {type:"SiAbs",v:this.parseV(),f:this.parseF()};
    if(this.isReal()){
      var r=this.parseR();
      var clause=this.collectTuClauses();
      if(clause){ return {type:"RelClause",head:"si",r:r,clause:clause}; }
      return {type:"SiSimple",r:r};
    }
    this.err("'si' requires a variable V or content word R");
  };

  var PU_SLOT=["mo","te","ti","to"];
  Parser.prototype.parsePu=function(){
    this.expect("mi");
    var added=[]; // binding keys introduced by this mi, restored afterwards
    var _t0=this.peek();
    // event mode: mi V (…)* lo
    if(_t0 && _t0.cls==="func" && VHEAD.has(_t0.kind)){
      var v=this.parseV(); var vk=varKey(v);
      if(this.bound[vk]) this.err("mi event variable '"+vk+"' conflicts with an already-bound variable of the same name in scope (would silently shadow); use another event variable, or rename the outer variable");
      this.bound[vk]=true; added.push(vk);
      var bodyE=this.parsePuBody();
      this.closeBracket("lo");
      for(var r1=0;r1<added.length;r1++) delete this.bound[added[r1]];
      return {type:"Pu",v:v,heads:null,body:bodyE,bind:true,implicit:false};
    }
    // item-row mode: mi (T V?)* (…)* lo
    var heads=[];
    while(canStartT(this.peek())){
      var H=this.parseT(); var vv=null; var nx=this.peek();
      if(nx&&nx.cls==="func"&&(VAR_HEAD.has(nx.kind)||nx.kind==="ne")) vv=this.parseV();
      if(!vv && heads.length<4 && this.bound[PU_SLOT[heads.length]]) this.err("mi auto slot "+PU_SLOT[heads.length]+" conflicts with an already-bound variable of the same name in scope (would silently shadow); name this mi head with ne R, or rename the outer variable");
      if(vv){ var bk=varKey(vv); if(this.bound[bk]) this.err("mi head variable '"+bk+"' conflicts with a variable of the same name in scope (would silently shadow); use ne R naming or rename the outer variable"); this.bound[bk]=true; added.push(bk); }
      else if(heads.length<4){ var sk=PU_SLOT[heads.length]; if(sk!=="mo"){ this.bound[sk]=true; added.push(sk); } }
      heads.push({t:H,v:vv});
    }
    var seen={};
    for(var _i=0;_i<heads.length;_i++){ if(_i>=4&&!heads[_i].v) this.err("mi item row: item "+(_i+1)+" must be named (the first 4 may be unnamed auto-slots mo/te/ti/to; name the rest with ne R)"); if(heads[_i].v){ var _ky=varKey(heads[_i].v); if(seen[_ky]) this.err("duplicate variable name in the mi item row"); seen[_ky]=1; } }
    /* implicit event: anonymous & local to this mi (no ta reservation) */
    var body=this.parsePuBody();
    this.closeBracket("lo");
    for(var r2=0;r2<added.length;r2++) delete this.bound[added[r2]];
    return {type:"Pu",v:null,heads:heads,body:body,bind:false,implicit:heads.length===0};
  };
  // mi clause body: adjacent clauses default to AND; explicit pa/po/pe/pi allowed; no for negation; ki…lo or (...) grouping. Does not consume the closing lo.
  Parser.prototype.parsePuBody=function(){
    var acc=this.parsePuOperand();
    while(true){
      var t=this.peek();
      if(!t) break;
      if(t.cls==="func" && t.kind==="lo") break; // left for the caller to close
      var op=null;
      if(t.cls==="func" && (t.kind==="pa"||t.kind==="po"||t.kind==="pe"||t.kind==="pi")){ op=t.kind; this.next(); }
      else if(this.canStartPuOperand(t)){ op="pa"; } // adjacent with no connective => default AND
      else break;
      var rhs=this.parsePuOperand();
      if(op==="pa"){ acc = (acc.type==="And")? {type:"And",parts:acc.parts.concat([rhs])} : {type:"And",parts:[acc,rhs]}; }
      else { acc = {type:"Conn",op:op,a:acc,b:rhs}; }
    }
    return acc;
  };
  Parser.prototype.canStartPuOperand=function(t){
    if(!t) return false;
    if(t.cls==="real") return true;
    if(t.cls==="lparen") return true;
    if(t.cls==="func" && (t.kind==="no"||t.kind==="ki"||t.kind==="mi")) return true;
    return false;
  };
  Parser.prototype.parsePuOperand=function(){
    var t=this.peek();
    if(!t) this.err("missing mi clause");
    if(t.cls==="func" && t.kind==="no"){ this.next(); return {type:"Not",f:this.parsePuOperand()}; }
    if(t.cls==="func" && t.kind==="ki"){ this.next(); var inner=this.parsePuBody(); this.closeBracket("lo"); return {type:"Group",f:inner}; }
    if(t.cls==="func" && t.kind==="mi"){ return this.parsePu(); }
    if(t.cls==="lparen"){ this.next(); var body=this.parsePuBody(); this.expectRP(); return {type:"Group",f:body}; }
    if(t.cls==="real"){ return {type:"RoClause",r:this.parseR(),args:this.parseTstar()}; }
    this.err("a mi clause must be a predicate R T*, a no-negation, ki…lo, or (...); got '"+t.raw+"'");
  };

  Parser.prototype.natural=function(n,min=0){if(!Number.isSafeInteger(n.value)||n.value<min)this.err('here requires a safe integer >= '+min+'');return n;};
  Parser.prototype.parseN=function(){return this.natural(this.parseNum());};
  // Num ::= [za] Int [ze Int] [yo [za] Int]  ; yo = scientific notation: mantissa x 10^exponent
  Parser.prototype.parseNum=function(){
    var neg=false, t0=this.peek();
    if(t0&&t0.cls==="nummark"&&t0.kind==="za"){ this.next(); neg=true; }
    var ds=[],ival=0;
    while(this.isNum()){ var w=this.next().raw,d=DIGITS[w]; if(d===undefined) this.err("illegal digit"); if(d>=10) this.err("core decimal does not support the digit '"+w+"'"); ds.push({w:w,d:d}); ival=ival*10+d; }
    if(ds.length===0) this.err("expected a numeral");
    var mant=ival, mantStr=String(ival), hasDec=false;
    if(this.peek()&&this.peek().cls==="nummark"&&this.peek().kind==="ze"){
      this.next(); var fds=[],fval=0;
      while(this.isNum()){ var w2=this.next().raw,d2=DIGITS[w2]; if(d2===undefined||d2>=10) this.err("illegal decimal digit"); fds.push({w:w2,d:d2}); fval=fval*10+d2; }
      if(fds.length===0) this.err("ze requires decimal digits");
      mant = ival + fval/Math.pow(10,fds.length); mantStr = String(ival)+"."+fds.map(function(x){return x.d;}).join(""); hasDec=true;
    }
    if(neg) mant=-mant;
    var sci=null, value=mant;
    if(this.peek()&&this.peek().cls==="nummark"&&this.peek().kind==="yo"){
      this.next(); var eneg=false, et=this.peek();
      if(et&&et.cls==="nummark"&&et.kind==="za"){ this.next(); eneg=true; }
      var eds=[],ev=0;
      while(this.isNum()){ var w3=this.next().raw,d3=DIGITS[w3]; if(d3===undefined||d3>=10) this.err("illegal exponent digit"); eds.push({w:w3,d:d3}); ev=ev*10+d3; }
      if(eds.length===0) this.err("yo requires an exponent");
      var E = eneg? -ev : ev;
      value = mant*Math.pow(10,E);
      sci = {mant:mantStr, exp:E, base:10, mantVal:mant};
    }
    if(!Number.isFinite(value)||Math.abs(value)>Number.MAX_SAFE_INTEGER || (mant!==0 && value===0)) this.err('value out of supported range');
    return {type:"Num", digits:ds, value:value, sci:sci, dec:hasDec, negative:neg};
  };
  Parser.prototype.parseDomain=function(){ var t=this.peek(); if(!t||t.cls==="rparen") this.err("wa requires a domain name D"); return this.next().raw; };
  Parser.prototype.parseName=function(){ var t=this.peek(); if(!t) this.err("expected a proper name"); return this.next().raw; };

  function isTuPred(f){return !!f && f.type==='Pred' && containsTu(f);}
  function isClauseShape(f){return containsTu(f);}
  Parser.prototype.collectTuClauses=function(){
    var clauses=[];
    while(true){
      var save=this.i, oldBound={...this.bound}, f;
      try{ f=this.parseF(); }catch(e){ this.i=save; this.bound=oldBound; break; }
      if(isClauseShape(f)){
        clauses.push(f);
        if(!isTuPred(f)) break;      // stop at a non-"predicate-shaped" clause (e.g. a pa conjunction)
        continue;                     // R tu-shaped clause: keep trying to stack (R5)
      }
      this.i=save; break;
    }
    if(clauses.length===0) return null;
    var clause=clauses[0];
    for(var ci=1;ci<clauses.length;ci++){ clause={type:"Conn",op:"pa",a:clause,b:clauses[ci]}; }
    return clause;
  };

  function containsTu(node){
    if(node==null||typeof node!=="object") return false;
    if(node.type==='Tu')return true;
    if(node.type==='Grp'||node.type==='RelClause')return false;
    for(var k in node){ if(k==="type") continue; var v=node[k];
      if(Array.isArray(v)){ for(var i=0;i<v.length;i++) if(containsTu(v[i])) return true; }
      else if(v&&typeof v==="object" && containsTu(v)) return true; }
    return false;
  }

  // W1: mo = anonymous free variable, usable as a hole in any formula (open formula, no truth value); no 'home' check anymore.

  // pragmatic-axis check: at most one per axis; evidence/measure modify statements only; pragmatics do not enter a ko proposition; a non-statement cannot be negated.
  function validatePragmas(root){
    var err=null;
    function chain(tags,node){ var cur=node; while(cur&&cur.type==="Pragma"){ tags.push(cur.tag); cur=cur.f; } return cur; }
    function walk(node,inKo){
      if(err) return;
      if(!node||typeof node!=="object") return;
      if(Array.isArray(node)){ node.forEach(function(x){walk(x,inKo);}); return; }
      var t=node.type;
      if(t==="Ko"){ walk(node.f,true); return; }
      if(t==="Not"){
        var inner=node.f; while(inner&&inner.type==="Pragma"){ if(FORCE.has(inner.tag)){ err="no cannot negate a non-statement (directive/commissive/question)"; return; } inner=inner.f; }
        walk(node.f,inKo); return;
      }
      if(t==="Pragma"){
        if(inKo){ err="pragmatic markers cannot appear inside a propositional ko (pragmatics live only in the top-level utterance, not in propositional content)"; return; }
        var tags=[]; var core=chain(tags,node);
        var f=0,e=0,ep=0;
        tags.forEach(function(tg){ if(FORCE.has(tg))f++; else if(EVID.has(tg))e++; else if(EPIST.has(tg))ep++; });
        if(f>1){ err="at most one FORCE marker per sentence (directive/commissive/question are mutually exclusive)"; return; }
        if(e>1){ err="at most one EVIDENCE marker per sentence (witnessed/hearsay/inferred/assumed are mutually exclusive)"; return; }
        if(ep>1){ err="at most one MEASURE marker per sentence (probable/perhaps are mutually exclusive)"; return; }
        if((e>=1||ep>=1) && f>=1){ err="evidence/measure may modify statements only (not attach to directives/commissives/questions)"; return; }
        walk(core,inKo); return;
      }
      for(var k in node){ if(k==="type") continue; var v=node[k]; if(v&&typeof v==="object") walk(v,inKo); }
    }
    walk(root,false);
    return err;
  }

  // Lower the frame to ordinary predicates before checking or displaying it.
  function lower(n) {
    if (!n || typeof n !== 'object') return n;
    if (Array.isArray(n)) return n.map(lower);
    if (n.type !== 'Pu') {
      const copy = {};
      for (const k of Object.keys(n)) copy[k] = lower(n[k]);
      return copy;
    }
    const heads = n.heads || [];
    const first = n.v || (heads.length && heads[0].v) || {type:'Var', name:'mo'};
    function leaf(node) {
      if (node.type === 'Pu') return lower(node);
      if (node.type !== 'RoClause') {
        const out = {...node};
        for (const key of ['a','b','f']) if (out[key]) out[key] = leaf(out[key]);
        if (out.parts) out.parts = out.parts.map(leaf);
        return out;
      }
      let mentions = false;
      function slot(t) {
        if (t.type === 'Mark') return {...t, term:slot(t.term)};
        if (t.type === 'Mo') { mentions = true; return first; }
        if (varKey(t) && varKey(t) === varKey(first)) mentions = true;
        return lower(t);
      }
      const args = node.args.map(slot);
      if (!mentions && heads.length <= 1) args.unshift(first);
      return {type:'Pred', r:node.r, args};
    }
    let body = leaf(n.body);
    if (!heads.length) return {type:'Quant', op:'me', v:first, f:body};
    for (let i=heads.length-1; i>=0; i--) {
      const v=heads[i].v || {type:'Var',name:PU_SLOT[i]};
      body={type:'LetHead',v,t:lower(heads[i].t),f:body};
    }
    return body;
  }

  function check(root) {
    const free = new Map(), deferred = [], stack = [];
    function fail(s) { throw new Error(s); }
    function unknown() { return {ref:null}; }
    function prune(t) { return t && t.ref ? (t.ref=prune(t.ref)) : t; }
    function occurs(x,t) { t=prune(t); return x===t || (Array.isArray(t) && t.slice(1).some(y=>occurs(x,y))); }
    function unify(a,b) {
      a=prune(a); b=prune(b); if (a===b) return;
      if (typeof a==='object' && !Array.isArray(a)) {
        if (occurs(a,b)) fail('type error: self-application requires an infinite recursive type');
        a.ref=b; return;
      }
      if (typeof b==='object' && !Array.isArray(b)) return unify(b,a);
      if (!Array.isArray(a)||!Array.isArray(b)||a[0]!==b[0]) fail('type incompatible: '+show(a)+' vs '+show(b));
      a.slice(1).forEach((x,i)=>unify(x,b[i+1]));
    }
    function show(t) { t=prune(t); return Array.isArray(t)?t[0]+'('+t.slice(1).map(show).join(',')+')':typeof t==='string'?t:'e'; }
    function finite(t) { t=prune(t); return Array.isArray(t)?t.slice(1).every(finite):t!=='U'; }
    function set(x) {return ['set',x];}
    function variable(n,env) { const k=varKey(n); if(env.has(k))return env.get(k); if(!free.has(k))free.set(k,unknown()); return free.get(k); }
    function bind(v,env) {const e=new Map(env), x=v.type==='RankVar'?'U':unknown(); e.set(varKey(v),x); return [e,x];}
    function infer(n,env,center,top=false) {
      const t=x=>infer(x,env,center), f=x=>unify(t(x),'p');
      const member=(v,a)=>{let z=prune(a);if(z==='universe'){deferred.push(()=>{if(!finite(v)&&prune(v)!=='U')fail('a universe member must have a finite type or be a boxed object');});return;} unify(a,set(v));};
      switch(n.type){
        case 'Text': for(const x of n.items) infer(x,new Map(),null,true);return 'p';
        case 'Phatic':case 'Interj':case 'Profile':case 'True':case 'False':return 'p';
        case 'Var':case 'VarName':case 'RankVar':return variable(n,env);
        case 'Mo':return unknown();
        case 'Tu':if(!center)fail('tu needs a relative-clause center');return center;
        case 'PredV':unify(variable(n.v,env),'p');return 'p';
        case 'Pred':case 'EnApply':for(const a of n.args){if(a.type==='List')a.items.forEach(t);else t(a);}return 'p';
        case 'DiF':n.items.forEach(function(x){f(x);});return 'p';
        case 'List':fail('di…do may only be a predicate argument directly');break;
        case 'Quant':case 'NumQuant':case 'AtLeast':{const [e]=bind(n.v,env);unify(infer(n.f,e,center),'p');return 'p';}
        case 'LetHead':{const value=t(n.t),[e,x]=bind(n.v,env);unify(value,x);unify(infer(n.f,e,center),'p');return 'p';}
        case 'Distribute':case 'SiAbs':{const [e,x]=bind(n.v,env);if(n.t)member(x,t(n.t));unify(infer(n.f,e,center),'p');return n.t?'p':set(x);}
        case 'RelClause':case 'Grp':{const x=unknown();if(n.clause)unify(infer(n.clause,env,x),'p');return n.head==='le'?x:set(x);}
        case 'Rel':{let a=t(n.a),b=t(n.b);if(n.op==='la')unify(a,b);else if(n.op==='lu')member(a,b);else {const x=unknown();unify(a,set(x));unify(b,set(x));}return 'p';}
        case 'Ko':case 'Group':case 'Not':f(n.f);return 'p';
        case 'Project':return infer(n.f,env,center,top);
        case 'Domain':return 'p';
        case 'Pragma':if(!top)fail('sentence-level pragmatic markers are top-level only');unify(infer(n.f,env,center,true),'p');return 'p';
        case 'Dup':case 'Reset':if(!top)fail('du/so may update the stack only at the top level of discourse');if(n.type==='Reset')stack.length=0;f(n.f);if(n.type==='Dup')stack.push(n.f);return 'p';
        case 'Da':if((n.n?n.n.value:1)>stack.length)fail('da anaphora out of range');return 'p';
        case 'And':n.parts.forEach(f);return 'p';
        case 'Conn':case 'Ka':f(n.a);f(n.b);return 'p';
        case 'Annot':f(n.side);f(n.f);return 'p';
        case 'Mark':return t(n.term);
        case 'QuoteStruct':{const sl=stack.length;n.fs.forEach(f=>infer(f,new Map(),null));stack.length=sl;return 'e';}
        case 'Na':{const x=n.r?['concept','e']:t(n.term); deferred.push(()=>{if(!finite(x)||prune(x)==='universe')fail('na accepts only finite-order items');});return ['concept',x];}
        case 'Ku':return ['pair',t(n.a),t(n.b)];
        case 'Su':case 'Se':{const x=set(unknown());unify(t(n.a),x);unify(t(n.b),x);return x;}
        case 'FeTerm':return 'universe';
        case 'UnivApply':member(t(n.t),'universe');return 'p';
        case 'En':case 'SiSimple':case 'Ni':(n.args||[]).forEach(t);return set(unknown());
        case 'Le':case 'Ord':return unknown();
        case 'Len':case 'Quote':case 'RawQuote':case 'QuoteStruct':case 'LeNum':return 'e';
        default:fail('undefined node '+n.type);
      }
    }
    const type=infer(lower(root),new Map(),null,true);deferred.forEach(fn=>fn());return show(type);
  }

  function parse(text){
    var toks=tokenize(text), p=new Parser(toks);
    try{
      var ast=p.parseText();
      var _pe=validatePragmas(ast);
      if(_pe) return {ok:false,tokens:toks,error:{message:_pe,token:null,pos:null}};
      return {ok:true,tokens:toks,ast:ast,inferred:check(ast)};
    }
    catch(e){ if(e&&e.name==="ParseError") return {ok:false,tokens:toks,error:{message:e.message,token:e.tok?e.tok.raw:null,pos:e.tok?e.tok.pos+1:null}};
      return {ok:false,tokens:toks,error:{message:String(e&&e.message||e)}}; }
  }
  function parseTerm(text){
    var toks=tokenize(text), p=new Parser(toks);
    try{ var t=p.parseT(); if(!p.eof()) p.err("extra symbols after the item"); var err=validatePragmas(t);if(err)p.err(err);return {ok:true,tokens:toks,ast:t,inferred:check(t)}; }
    catch(e){ if(e&&e.name==="ParseError") return {ok:false,tokens:toks,error:{message:e.message,token:e.tok?e.tok.raw:null}};
      return {ok:false,error:{message:String(e)}}; }
  }

  function fmt(n,ind){
    ind=ind||0; var pad=new Array(ind+1).join("  "); function sub(x){return fmt(x,ind+1);}
    if(n==null) return pad+"<null>"; if(typeof n!=="object") return pad+String(n);
    var t=n.type;
    switch(t){
      case "Text": return pad+"Text\n"+n.items.map(function(x){return fmt(x,ind+1);}).join("\n");
      case "True": return pad+"True ⊤"; case "False": return pad+"False ⊥";
      case "Not": return pad+"Not ¬\n"+sub(n.f);
      case "Conn": return pad+"Conn "+n.op+"\n"+sub(n.a)+"\n"+sub(n.b);
      case "And": return pad+"And ∧\n"+n.parts.map(sub).join("\n");
      case "DiF": return pad+"DiF di…do conjunction\n"+n.items.map(sub).join("\n");
      case "Quant": return pad+"Quant "+n.op+" ("+n.v.name+")\n"+sub(n.f);
      case "Rel": return pad+"Rel "+n.op+"\n"+sub(n.a)+"\n"+sub(n.b);
      case "Ka": return pad+"Ka ⊨\n"+sub(n.a)+"\n"+sub(n.b);
      case "Group": return pad+"Group ki…lo\n"+sub(n.f);
      case "Pragma": return pad+"Pragma "+n.tag+(n.term?" (item)":"")+"\n"+(n.term?sub(n.term)+"\n":"")+sub(n.f);
      case "Push": return pad+"Push ⤒";
      case "Dup": return pad+"Dup push\n"+sub(n.f);
      case "Reset": return pad+"Reset reset\n"+sub(n.f);
      case "Phatic": return pad+"Phatic phatic o "+n.yv;
      case "Interj": return pad+"Interj interjection "+n.kind;
      case "Annot": return pad+"Annot ke parenthetical/aside\n"+sub(n.side)+"\n"+sub(n.f);
      case "Project": return pad+"Project we projection\n"+sub(n.f);
      case "Domain": return pad+"Domain wa @"+n.d;
      case "Distribute": return pad+"Distribute de\n"+sub(n.v)+"\n"+sub(n.t)+"\n"+sub(n.f);
      case "AtLeast": return pad+"AtLeast nu\n"+sub(n.n)+"\n"+sub(n.v)+"\n"+sub(n.f);
      case "UnivApply": return pad+"UnivApply fe\n"+sub(n.t);
      case "Pred": return pad+"Pred "+n.r.name+"  arity="+n.args.length+(n.args.length?"\n"+n.args.map(sub).join("\n"):"");
      case "PredV": return pad+"PredV  arity="+n.args.length+"\n"+sub(n.v)+(n.args.length?"\n"+n.args.map(sub).join("\n"):"");
      case "NumQuant": return pad+"NumQuant exactly "+n.n.value+(n.form==="si"?"(si)":"")+"\n"+sub(n.v)+"\n"+sub(n.f);
      case "Pu": return pad+"Pu frame (R3′"+(n.implicit?" ·implicit event e":"")+")\n"+(n.bind&&n.v?sub(n.v)+"\n":"")+((n.heads&&n.heads.length)?"heads["+n.heads.map(function(h){return (h.v?h.v.name:(h.t&&h.t.r?h.t.r.name:"?"));}).join(",")+"]\n":"")+(n.body?sub(n.body):"");
      case "RoClause": return pad+"RoClause "+n.r.name+(n.args.length?"\n"+n.args.map(sub).join("\n"):"");
      case "Le": return pad+"Le (the)\n"+sub(n.r);
      case "Mark": return pad+"Mark "+n.tag+" marker\n"+sub(n.term);
      case "LeNum": return pad+"LeNum (numeral item) "+n.num.value;
      case "RelClause": return pad+"RelClause "+n.head+" (relative clause)\n"+sub(n.r)+"\n"+sub(n.clause);
      case "SiAbs": return pad+"SiAbs {…}\n"+sub(n.v)+"\n"+sub(n.f);
      case "SiSimple": return pad+"SiSimple (≙ si ta R ta)\n"+sub(n.r);
      case "Na": return pad+"Na concept c\n"+(n.r? sub(n.r) : sub(n.term));
      case "Ko": return pad+"Ko proposition p"+(n.auto?" [auto]":"")+"\n"+sub(n.f);
      case "Ni": return pad+"Ni (non-R R)\n"+sub(n.neg)+"\n"+sub(n.head)+(n.args.length?"\n"+n.args.map(sub).join("\n"):"");
      case "Ku": return pad+"Ku pair\n"+sub(n.a)+"\n"+sub(n.b);
      case "Su": return pad+"Su ∪\n"+sub(n.a)+"\n"+sub(n.b);
      case "Se": return pad+"Se ∩\n"+sub(n.a)+"\n"+sub(n.b);
      case "Grp": return pad+"Grp group "+(n.det||"sa")+" "+(n.num?((n.atleast?"≥":"")+n.num.value+" "):"")+n.r.name+(n.num?("\n"+sub(n.num)):"")+"\n"+sub(n.r)+(n.clause?("\n[F_tu]\n"+sub(n.clause)):"");
      case "Ord": return pad+"Ord ordinal "+n.num.value+(n.r?(" "+n.r.name):"")+(n.r?"\n"+sub(n.r):"");
      case "FeTerm": return pad+"FeTerm"+(n.ord?" (order<="+n.ord.value+")":"");
      case "Da": return pad+"Da pop"+(n.n?" #"+n.n.value:"");
      case "En": return pad+"N⟨"+n.name+"⟩ naming predicate";
      case "Quote": case "RawQuote": return pad+"RawQuote ⌜"+n.text+"⌝";
      case "QuoteStruct": return pad+"QuoteStruct pu…"+(n.implicit?"fu(omitted)":"fu")+"\n"+(n.fs||[]).map(sub).join("\n");
      case "Len": return pad+"Len (= le en "+n.name+")";
      case "EnApply": return pad+"N⟨"+n.name+"⟩ apply"+(n.args.length?"\n"+n.args.map(sub).join("\n"):""); case "Mo": return pad+"Mo unknown slot _"; case "Tu": return pad+"Tu center variable";
      case "R": return pad+"R "+n.name; case "Var": return pad+"Var "+n.name;
      case "VarName": return pad+"VarName ne "+n.r.name;
      case "RankVar": return pad+"RankVar fe"+(n.ord?"≤"+n.ord.value:"")+"\n"+sub(n.v);
      case "Num": return pad+"Num "+n.value+" ["+n.digits.map(function(x){return x.w;}).join(" ")+"]";
      case "BaseDecl": return pad+"BaseDecl base"+(n.num?" "+n.num.value:" reset");
      default: return pad+t+" "+JSON.stringify(n);
    }
  }


  // ===== logical-form rendering (sugar expanded to core) =====
  var CANON={ta:"x",te:"y",ti:"z",to:"w"};
  function varKey(v){
    if(!v) return null;
    if(v.type==="Var") return v.name;
    if(v.type==="VarName") return "ne:"+v.r.name;
    if(v.type==="RankVar") return varKey(v.v);
    return null;
  }
  function Logic(opts){
    this.free=new Set();
    this.pool=["x","y","z","w","u","v","p","q","r","s","a","b","c","d","m","n","k","l","e","f","g","h","i","j","o","t"];
    this.k=0; this.dstack=[];
    this.opMod=(opts&&(opts.op==='unfold'||opts.op===true||opts.din==='unfold'||opts.din===true))?'unfold':'fold';
    this.dinMod=this.opMod;
  }
  Logic.prototype.fresh=function(){ var b=this.pool[this.k%this.pool.length]; var n=Math.floor(this.k/this.pool.length); this.k++; return n? (b+n):b; };
  Logic.prototype.lookup=function(env,key){
    for(var i=env.length-1;i>=0;i--){ if(env[i][key]!==undefined) return env[i][key]; }
    return null;
  };
  function sym(env,L,node){
    // node: Var / VarName / RankVar ; returns display symbol
    var key=varKey(node);
    var got=L.lookup(env,key);
    if(got) return got;
    if(node.type==='Var'){L.free.add(node.name);return node.name;}
    if(node.type==='VarName')return 'ne·'+node.r.name;
    if(node.type==="RankVar") return sym(env,L,node.v);
    return "?";
  }
  function quantSym(op){ return op==="ma"?"∀":op==="me"?"∃":"∃!"; }
  function connSym(op){ return {pa:"∧",po:"∨",pe:"→",pi:"↔"}[op]; }

  Logic.prototype.OPDEF={
    // din: an ordinary predicate (black box) -> unfolds to the dynamic (donkey) reading of its ko proposition
    din:function(L,n,env){
      var ko=null;
      for(var _i=n.args.length-1;_i>=0;_i--){ if(n.args[_i]&&n.args[_i].type==='Ko'){ ko=n.args[_i]; break; } }
      if(!ko) return null;
      var dyn=L._dynamizeAst(ko.f);
      return L.form(dyn, env);
    },
    // most / majority: |A∩B| > |A∖B|
    mos:function(L,n,env){
      if(!n.args||n.args.length!==2) return null;
      var A=L.term(n.args[0],env), B=L.term(n.args[1],env);
      var na=L.fresh(), nc=L.fresh(), nd=L.fresh();
      return "∃"+na+"∃"+nc+"∃"+nd+"( num("+A+", "+na+") ∧ num(("+A+" ∩ "+B+"), "+nc+") ∧ subta("+na+", "+nc+", "+nd+") ∧ mel("+nc+", "+nd+") )";
    }
  };
  Logic.prototype.term=function(n,env){
    var self=this;
    function T(x){return self.term(x,env);}
    switch(n.type){
      case "Var": case "VarName": case "RankVar": return sym(env,this,n);
      case "Mo": self.free.add("_"); return "_";
      case "Tu": { var _tu=self.lookup(env,"tu"); return _tu!=null?_tu:"«tu»"; }
      case "Na": return "c⟨"+(n.r? n.r.name : T(n.term))+"⟩";
      case "Ko": return "["+this.form(n.f,env)+"]";
      case "Ni": return "("+n.head.name+" ∧ ¬"+n.neg.name+")"+(n.args.length?"⟨"+n.args.map(T).join(",")+"⟩":"");
      case "Le": return "ι⟨"+n.r.name+"⟩";
      case "LeNum": return String(n.num.value);
      case "List": return "⟪di…do as predicate argument only (distribution); use si for a set⟫";
      case "RelClause": {
        var tuv=this.fresh(); var e2=env.concat([{tu:tuv}]);
        var body=this.form(n.clause,e2);
        var head=n.head==="si"?"{":"ι⟨";
        return head+n.r.name+" | "+body+(n.head==="si"?"}":"⟩");
      }
      case "SiAbs": {
        var k=this.fresh(); var e2=env.concat([{}]); e2[e2.length-1][varKey(n.v)]=k;
        return "{"+k+" | "+this.form(n.f,e2)+"}";
      }
      case "SiSimple": { var x=this.fresh(); return "{"+x+" | "+n.r.name+"("+x+")}"; }
      case "Grp": if(n.clause){ var _gv=this.fresh(); var _ge=env.concat([{tu:_gv}]); return "{"+_gv+"|"+n.r.name+"("+_gv+") ∧ "+this.form(n.clause,_ge)+"}"; } return (n.det==="le")? (n.num? ("σ⟨"+n.num.value+"·"+n.r.name+"⟩") : ("ι⟨"+n.r.name+"⟩")) : (n.num? ("⟨"+(n.atleast?"≥":"")+n.num.value+"·"+n.r.name+"⟩") : ("{x|"+n.r.name+"(x)}"));
      case "Ku": return "⟨"+T(n.a)+", "+T(n.b)+"⟩";
      case "Su": return "("+T(n.a)+" ∪ "+T(n.b)+")";
      case "Se": return "("+T(n.a)+" ∩ "+T(n.b)+")";
      case "Ord": {
        var _m=n.num.value-1;
        if(n.num.value<1) return "«ordinal must be >=1»";
        var _ov=this.fresh();
        if(n.r) return "ι⟨"+n.r.name+" | #{y≺"+_ov+" : "+n.r.name+"(y)} = "+_m+"⟩";
        return "ι⟨"+_ov+" | #{y≺"+_ov+"} = "+_m+"⟩";
      }
      case "FeTerm": return n.ord? ("V≤"+n.ord.value) : "U";
      case "Da": { var _idx=n.n?n.n.value:1; var _j=this.dstack.length-_idx; if(_j<0||_j>=this.dstack.length) return "«da:"+_idx+" out of range»"; return this.dstack[_j].name; }
      case "RawQuote": return "⌜"+n.text+"⌝";
      case "QuoteStruct": {
        var _sf=new Set(this.free), _sd=this.dstack; this.dstack=[];
        var _parts=(n.fs||[]).map(function(f){return self.form(f,[]);});
        this.dstack=_sd; this.free=_sf;
        var _dp=(n.domains&&n.domains.length)?("@"+n.domains.join(" @")+" ; "):"";
        return "⌜"+_dp+_parts.join(" ; ")+"⌝"+(n.implicit?"〔fu omitted〕":"");
      }
      case "En": return "N⟨"+n.name+"⟩";
      case "Quote": case "RawQuote": return "⌜"+n.text+"⌝";
      
      case "Len": return "ι⟨N⟨"+n.name+"⟩⟩";
      case "Mark": return "["+n.tag+"]"+T(n.term);
      case "R": return n.r? n.r.name : n.name;
      default: return "«"+n.type+"»";
    }
  };

  function cardStr(L,xx,N){
    N=Number(N);
    if(!isFinite(N) || N<0) return "«illegal cardinality»";
    if(N>MAX_SAFE_N) return "|"+xx+"|=«too large:"+N+"»";
    if(N===0){const z=L.fresh();return '(¬∃'+z+'('+z+' ∈ '+xx+'))';}
    if(N<=SMALL_N) return cntStr(L,xx,N);
    return "|"+xx+"|="+N;
  }
  function cntStr(L,xx,N){N=Number(N);if(N===0)return "(\u00ac\u2203z(z \u2208 "+xx+"))";var ws=[];for(var i=0;i<N;i++)ws.push(L.fresh());var parts=ws.map(function(w){return "("+w+" \u2208 "+xx+")";});for(var i=0;i<N;i++)for(var j=i+1;j<N;j++)parts.push("("+ws[i]+"\u2260"+ws[j]+")");var z=L.fresh();parts.push("\u2200"+z+"( ("+z+" \u2208 "+xx+") \u2192 ("+ws.map(function(w){return z+"="+w;}).join(" \u2228 ")+") )");return "\u2203"+ws.join("\u2203")+"( "+parts.join(" \u2227 ")+" )";}
  function atLeastStr(L,xx,N){
    N=Number(N);
    if(!isFinite(N)||N<0) return "«illegal cardinality»";
    if(N>MAX_SAFE_N) return "|"+xx+"|≥«too large:"+N+"»";
    if(N===0) return "⊤";
    if(N===1){const z=L.fresh();return '(∃'+z+'('+z+' ∈ '+xx+'))';}
    if(N<=SMALL_N){
      var ws=[]; for(var i=0;i<N;i++) ws.push(L.fresh());
      var parts=ws.map(function(w){return "("+w+" ∈ "+xx+")";});
      for(var a=0;a<N;a++)for(var b=a+1;b<N;b++)parts.push("("+ws[a]+"≠"+ws[b]+")");
      return "∃"+ws.join("∃")+"( "+parts.join(" ∧ ")+" )";
    }
    return "|"+xx+"|≥"+N;
  }
  Logic.prototype.form=function(n,env){
    var self=this;
    function F(x){return self.form(x,env);}
    function T(x){return self.term(x,env);}
    var binds=[];
    function XT(t){ return self.extractTerm(t, binds); }
    function W(core){
      if(!binds.length) return core;
      var ex=binds.map(function(b){return "∃"+b.v;}).join("");
      var cs=binds.map(function(b){ var setb; if(b.clause){ var _ev=self.fresh(); var _ee=env.concat([{tu:_ev}]); setb="{"+_ev+"|"+b.r.name+"("+_ev+") \u2227 "+self.form(b.clause,_ee)+"}"; } else { setb="{x|"+b.r.name+"(x)}"; } var s=b.v+" \u2286 "+setb; if(!b.num)s+=' ∧ '+b.v+' ≠ ∅'; if(b.num) s=s+" \u2227 "+(b.atleast?atLeastStr(self,b.v,b.num.value):cardStr(self,b.v,b.num.value)); return s; });
      return ex+"( "+cs.join(" ∧ ")+" ∧ "+core+" )";
    }
    switch(n.type){
      case "True": return "⊤";
      case "Push": return "⤒";
      case "Dup": { var _s=this.form(n.f,env); var _nm="P"+(this.dstack.length+1); this.dstack.push({name:_nm,str:_s}); return _nm+" ≔ "+_s; }
      case "Reset": { this.dstack=[]; return "↺ "+this.form(n.f,env); }
      case "EnApply": { if(n.args.some(a=>a.type==='List'))return self.listExpand(n,env); var args=n.args.map(function(g){return T(XT(g));}); return W("N⟨"+n.name+"⟩"+(args.length?("("+args.join(", ")+")"):"()")); }
      case "False": return "⊥";
      case "Not": if(n.f.type==='Group')return F({type:'Not',f:n.f.f}); if(n.f&&n.f.type==="Annot"){ return F({type:"Annot",side:n.f.side,f:{type:"Not",f:n.f.f}}); } return "¬("+F(n.f)+")";
      case "Conn": return "("+F(n.a)+" "+connSym(n.op)+" "+F(n.b)+")";
      case "DiF": return "("+n.items.map(F).join(" ∧ ")+")";
      case "Quant": {
        var k=this.fresh(); var e2=env.concat([{}]); e2[e2.length-1][varKey(n.v)]=k;
        var rank = n.v.type==="RankVar" ? (n.v.ord?(":ord≤"+n.v.ord.value):":U") : "";
        return quantSym(n.op)+k+rank+"("+this.form(n.f,e2)+")";
      }
      case "Rel": { var a=T(XT(n.a)), b=T(XT(n.b)); var s={la:"=",li:"⊆",lu:"∈"}[n.op]; return W("("+a+" "+s+" "+b+")"); }
      case "Group": return F(n.f);
      case "Pragma": { if(n.term){ var tt=T(XT(n.term)); return W("⟨"+n.tag+" "+tt+"⟩("+F(n.f)+")"); } return "⟨"+n.tag+"⟩ "+F(n.f); }
      case "Annot": { var side=n.side.type==="Pred" ? n.side.r.name+"("+n.side.args.map(function(g){return g.type==="Ko"?"["+self.form(g.f,env)+"]":T(g);}).join(", ")+")" : F(n.side); return F(n.f)+" ⟨aside: "+side+"⟩"; }
      case "Project": return F(n.f);
      case "Domain": return "@"+n.d;
      case "Pred": { if(n.args.some(function(a){return a.type==="List";})){ return self.listExpand(n,env); }
        if(self.opMod==='unfold' && n.r && n.r.name && Logic.prototype.OPDEF && Logic.prototype.OPDEF[n.r.name]){ var u=Logic.prototype.OPDEF[n.r.name](self,n,env); if(u!=null) return u; }
        var args=n.args.map(function(g){return T(XT(g));}); var core=n.r.name+"("+args.join(", ")+")"; return W(core); }
      case "PredV": { if(n.args.some(function(a){return a.type==="List";})){ return self.listExpand(n,env); } var args=n.args.map(function(g){return T(XT(g));}); var core=sym(env,this,n.v)+(args.length?("("+args.join(", ")+")"):""); return W(core); }
      case "Ka": { function P(t){ return t.type==="Ko" ? self.form(t.f,env) : T(XT(t)); } return W("("+P(n.a)+" ⊨ "+P(n.b)+")"); }
      case "UnivApply": return W("U("+T(XT(n.t))+")");
      case "Distribute": {
        var kd=this.fresh(); var e2=env.concat([{}]); e2[e2.length-1][varKey(n.v)]=kd; var inner=this.form(n.f,e2);
        var tt=XT(n.t);
        return W("∀"+kd+"( ("+kd+" ∈ "+T(tt)+") → "+inner+" )");
      }
      case "AtLeast": return this.expandNum(n,env,true);
      case "NumQuant": return this.expandNum(n,env,false);
      case 'And':return '('+n.parts.map(F).join(' ∧ ')+')';
      case 'LetHead': {
        const rhs=T(XT(n.t)), k=this.fresh(), frame={}; frame[varKey(n.v)]=k;
        return W('∃'+k+'( ('+k+' = '+rhs+') ∧ '+self.form(n.f,env.concat([frame]))+' )');
      }
      case "Pu": return this.expandPu(n,env);
      default: return "«"+n.type+"»";
    }
  };

  // hoist sa-groups (Grp det=sa) in item T up to an ∃X binding at the formula level; recurse into item constructors.
  Logic.prototype.listExpand=function(n,env){
    var self=this;
    var sets=n.args.map(function(a){ return a.type==="List"? a.items : [a]; });
    var combos=[[]];
    sets.forEach(function(opts){ var nc=[]; combos.forEach(function(pre){ opts.forEach(function(x){ nc.push(pre.concat([x])); }); }); combos=nc; });
    var parts=combos.map(function(combo){ return self.form({type:n.type, r:n.r, name:n.name, v:n.v, args:combo}, env); });
    return parts.length===1? parts[0] : "("+parts.join(" ∧ ")+")";
  };

  Logic.prototype.extractTerm=function(t,binds){
    if(!t) return t;
    switch(t.type){
      case "Grp":
        if(t.det==="sa"){ var v="X"+(this.pk=(this.pk||0)+1); binds.push({v:v,r:t.r,num:t.num,atleast:t.atleast,clause:t.clause}); return {type:"Var",name:v}; }
        return t;
      case "Ku": return {type:"Ku", a:this.extractTerm(t.a,binds), b:this.extractTerm(t.b,binds)};
      case "Su": return {type:"Su", a:this.extractTerm(t.a,binds), b:this.extractTerm(t.b,binds)};
      case "Se": return {type:"Se", a:this.extractTerm(t.a,binds), b:this.extractTerm(t.b,binds)};
      case "Mark": return {type:"Mark", tag:t.tag, term:this.extractTerm(t.term,binds)};
      case "Na": return t.term? {type:"Na", term:this.extractTerm(t.term,binds)} : t;
      default: return t;
    }
  };

  Logic.prototype.expandNum=function(n,env,atleast){
    var self=this; var m=n.n.value; var key=varKey(n.v);
    if(!isFinite(m) || m<0) return "«illegal numeral»";
    if(atleast && m===0)return '⊤';
    if(!atleast && m===0){
      var z=this.fresh(); var e0=env.concat([{}]); e0[e0.length-1][key]=z;
      return "¬∃"+z+"("+this.form(n.f,e0)+")";
    }
    // large N as a macro, avoiding O(N^2) expansion blow-up and guarding huge numbers
    if(m > SMALL_N){
      var km=this.fresh(); var em=env.concat([{}]); em[em.length-1][key]=km;
      return (atleast?"∃^{≥":"∃^{=")+m+"}"+km+"("+this.form(n.f,em)+")";
    }
    var syms=[]; var conj=[];
    for(var i=0;i<m;i++){ var s=this.fresh(); syms.push(s); var e2=env.concat([{}]); e2[e2.length-1][key]=s; conj.push(this.form(n.f,e2)); }
    var parts=[];
    if(conj.length) parts.push("("+conj.join(" ∧ ")+")");
    var distinct=[];
    for(var a=0;a<syms.length;a++)for(var b=a+1;b<syms.length;b++) distinct.push(syms[a]+"≠"+syms[b]);
    if(distinct.length) parts.push("("+distinct.join(" ∧ ")+")");
    if(!atleast){
      var z2=this.fresh(); var ez=env.concat([{}]); ez[ez.length-1][key]=z2;
      var disj=syms.map(function(s){return z2+"="+s;}).join(" ∨ ");
      parts.push("∀"+z2+"(("+this.form(n.f,ez)+") → ("+disj+"))");
    }
    return "∃"+syms.join("∃")+"("+parts.join(" ∧ ")+")";
  };

  Logic.prototype.expandPu=function(n,env){
    var self=this; var SLOT=["mo","te","ti","to"];
    // recurse over the mi clause-body tree: RoClause leaves rendered by leaf(); Not/Conn/Group keep structure
    function walk(node, leaf){
      if(!node) return "";
      switch(node.type){
        case "RoClause": return leaf(node);
        case "Not": return "¬("+walk(node.f,leaf)+")";
        case "Group": return walk(node.f,leaf);
        case "And": return node.parts.map(function(p){return walk(p,leaf);}).join(" ∧ ");
        case "Conn": return "("+walk(node.a,leaf)+" "+connSym(node.op)+" "+walk(node.b,leaf)+")";
        case "Pu": return self.expandPu(node, env);
        default: return "«"+node.type+"»";
      }
    }
    // leaf renderer: mo->moSym; if no mo and the head (autoKey) is not mentioned and prepend is allowed, prepend headSym as the first arg
    function makeLeaf(e, headSym, autoKey, autoPrepend, moSym){
      function render(c){
        var listAt=-1;
        for(var li=0;li<c.args.length;li++) if(c.args[li]&&c.args[li].type==="List"){listAt=li;break;}
        if(listAt>=0){
          return "("+c.args[listAt].items.map(function(item){var aa=c.args.slice();aa[listAt]=item;return render({r:c.r,args:aa});}).join(" ∧ ")+")";
        }
        var hasMo=false, mentions=false, rendered=[];
        for(var i=0;i<c.args.length;i++){ var a=c.args[i];
          if(a && a.type==="Mo"){ hasMo=true; rendered.push(null); }
          else { rendered.push(self.term(a,e)); if(autoKey && varKey(a)===autoKey) mentions=true; }
        }
        var outArgs=rendered.map(function(s){ return s===null? moSym : s; });
        if(!hasMo && autoPrepend && !mentions) outArgs=[headSym].concat(outArgs);
        return c.r.name+"("+outArgs.join(", ")+")";
      }
      return render;
    }
    // event mode: mi V … lo (implicit event variable k)
    if(n.bind){ var k=this.fresh(); var e2=env.concat([{}]); e2[e2.length-1][varKey(n.v)]=k;
      return "∃"+k+"("+walk(n.body, makeLeaf(e2,k,varKey(n.v),true,k))+")"; }
    // implicit event: no items after mi (bind ta as the event variable)
    if(n.heads.length===0){ var ke=this.fresh(); var e3=env.concat([{}]); e3[e3.length-1]["ta"]=ke;
      return "∃"+ke+"("+walk(n.body, makeLeaf(e3,ke,"ta",true,ke))+")"; }
    // item-row bindings
    var e4=env, syms=[];
    for(var i=0;i<n.heads.length;i++){ var kk=this.fresh(); var key=n.heads[i].v?varKey(n.heads[i].v):SLOT[i]; e4=e4.concat([{}]); e4[e4.length-1][key]=kk; syms.push(kk); }
    var eqs=[]; for(var j=0;j<n.heads.length;j++) eqs.push("("+syms[j]+" = "+self.term(n.heads[j].t,e4)+")");
    var bodyCore;
    if(n.heads.length===1){ bodyCore=walk(n.body, makeLeaf(e4,syms[0],(n.heads[0].v?varKey(n.heads[0].v):SLOT[0]),true,syms[0])); }
    else { bodyCore=walk(n.body, makeLeaf(e4,syms[0],null,false,syms[0])); } // multiple heads: no auto-prepend, mo->first head
    return syms.map(function(x){return "∃"+x;}).join("")+"( "+eqs.concat([bodyCore]).join(" ∧ ")+" )";
  };


  // ---- Layer1: iota presupposition (bare le R / le R-no-num -> ∃!x R(x)) ----
  Logic.prototype.iotaPresup=function(root){
    var self=this, out=[];
    function nameOf(x){ return x.r&&x.r.name ? x.r.name : (x.name||'?'); }
    function walk(x){
      if(x==null||typeof x!=='object') return;
      if(Array.isArray(x)){ x.forEach(walk); return; }
      if(x.type==='Le'){ var v=self.fresh(); out.push('∃!'+v+'('+nameOf(x)+'('+v+'))'); }
      else if(x.type==='Grp' && x.det==='le' && !x.num){ var v2=self.fresh(); out.push('∃!'+v2+'('+nameOf(x)+'('+v2+'))'); }
      for(var k in x){ if(k==='type') continue; walk(x[k]); }
    }
    walk(root); return out;
  };
  // ---- dynamic rendering: DPL-style; antecedent ∃ used in consequent -> ∀ pair ----
  Logic.prototype._dynamizeAst=function(root){
    function vk(v){ if(!v) return null; if(v.type==='Var') return v.name; if(v.type==='VarName') return 'ne:'+v.r.name; if(v.type==='RankVar') return vk(v.v); return null; }
    function occ(n,k){ if(n==null||typeof n!=='object') return false; if(Array.isArray(n)) return n.some(function(x){return occ(x,k);}); if(n.type==='Var') return n.name===k; if(n.type==='Quant'&&vk(n.v)===k) return false; for(var q in n){ if(q!=='type'&&occ(n[q],k)) return true; } return false; }
    function colMe(n,l){ if(n==null||typeof n!=='object') return; if(Array.isArray(n)){n.forEach(function(x){colMe(x,l);});return;} if(n.type==='Quant'&&n.op==='me') l.push(n); for(var k in n){ if(k!=='type') colMe(n[k],l);} }
    function strip(n,keys){ if(n==null||typeof n!=='object') return n; if(Array.isArray(n)) return n.map(function(x){return strip(x,keys);}); if(n.type==='Quant'&&n.op==='me'&&keys.has(vk(n.v))) return strip(n.f,keys); var o={}; for(var k in n){ o[k]=(k==='type')?n[k]:strip(n[k],keys);} return o; }
    var self=this;
    function go(n){
      if(n==null||typeof n!=='object') return n;
      if(Array.isArray(n)) return n.map(go);
      var o={}; for(var k in n){ o[k]=(k==='type')?n[k]:go(n[k]); }
      if(o.type==='Conn'&&o.op==='pe'){
        var a=o.a,b=o.b,l=[]; colMe(a,l); var vb={},ord=[];
        for(var i=0;i<l.length;i++){ var kk=vk(l[i].v); if(occ(b,kk)&&!(kk in vb)){ vb[kk]=l[i].v; ord.push(kk);} }
        if(ord.length){ var keys=new Set(ord); var core={type:'Conn',op:'pe',a:strip(a,keys),b:b}; for(var j=ord.length-1;j>=0;j--){ core={type:'Quant',op:'ma',v:vb[ord[j]],f:core}; } return core; }
      }
      return o;
    }
    return go(root);
  };


  // ---- B1: cross-sentence dynamic run (DRT-style); hoist an earlier ∃ to bind a later pronoun ----
  Logic.prototype._renderDynamicRun=function(items){
    var self=this;
    function vk(v){ if(!v)return null; if(v.type==='Var')return v.name; if(v.type==='VarName')return 'ne:'+v.r.name; if(v.type==='RankVar')return vk(v.v); return null; }
    function freeVars(n,bound,out){ if(n==null||typeof n!=='object')return; if(Array.isArray(n)){n.forEach(function(x){freeVars(x,bound,out);});return;} if(n.type==='Var'){if(!bound[n.name])out[n.name]=1;return;} if(n.type==='VarName'){var k='ne:'+n.r.name;if(!bound[k])out[k]=1;return;} if(n.type==='RankVar'){freeVars(n.v,bound,out);return;} if(n.type==='Quant'){var b2={};for(var q in bound)b2[q]=bound[q];b2[vk(n.v)]=1;freeVars(n.f,b2,out);return;} for(var kk in n){if(kk!=='type')freeVars(n[kk],bound,out);} }
    function posMe(n,acc){ if(n==null||typeof n!=='object')return; if(n.type==='Quant'){ if(n.op==='me')acc.push(n); posMe(n.f,acc); return; } if(n.type==='And'){n.parts.forEach(function(p){posMe(p,acc);});return;} if(n.type==='Conn'&&n.op==='pa'){posMe(n.a,acc);posMe(n.b,acc);return;} if(n.type==='Group'){posMe(n.f,acc);return;} }
    function strip(n,key){ if(n==null||typeof n!=='object')return n; if(Array.isArray(n))return n.map(function(x){return strip(x,key);}); if(n.type==='Quant'&&n.op==='me'&&vk(n.v)===key)return strip(n.f,key); var o={}; for(var k in n){o[k]=(k==='type')?n[k]:strip(n[k],key);} return o; }
    function renderOne(it){ if(it.type==='Domain')return self.form(it,[]); var a=self._dynamizeAst(it); var s=self.form(a,[]); var pp=self.iotaPresup(a); if(pp.length)s=pp.join(' ∧ ')+' ∧ '+s; return s; }
    var itemFree=[], itemMe=[];
    for(var i=0;i<items.length;i++){ var fv={}; if(items[i].type!=='Domain')freeVars(items[i],{},fv); itemFree.push(fv); var ms=[]; posMe(items[i],ms); itemMe.push(ms); }
    var hoist=[], seen={};
    for(var i=0;i<items.length;i++){ for(var m=0;m<itemMe[i].length;m++){ var kv=vk(itemMe[i][m].v); for(var j=i+1;j<items.length;j++){ if(itemFree[j][kv]&&!seen[kv]){ seen[kv]=1; hoist.push({key:kv,v:itemMe[i][m].v}); } } } }
    if(!hoist.length) return items.map(renderOne);
    if(items.some(function(it){return it.type==='Domain';})) return items.map(renderOne);
    var merged = items.length===1 ? items[0] : {type:'And',parts:items.slice()};
    for(var h=0;h<hoist.length;h++) merged=strip(merged,hoist[h].key);
    for(var h2=0;h2<hoist.length;h2++) merged={type:'Quant',op:'me',v:hoist[h2].v,f:merged};
    merged=self._dynamizeAst(merged);
    var body=self.form(merged,[]); var pp=self.iotaPresup(merged); if(pp.length)body=pp.join(' ∧ ')+' ∧ '+body;
    return [body];
  };

  Logic.prototype.text=function(ast){
    var self=this;
    if(ast.type==="Text"){
      var _mode="core", _parts=[], _items=ast.items, _i2=0;
      function _isFormula(it){ return it.type!=="Profile"&&it.type!=="Reset"&&it.type!=="Phatic"&&it.type!=="Interj"&&it.type!=="BaseDecl"; }
      while(_i2<_items.length){
        var it=_items[_i2];
        if(it.type==="Profile"){ _mode=it.name; _parts.push("["+it.name+"]"); _i2++; continue; }
        if(it.type==="Interj"){ _parts.push("❖"+it.kind); _i2++; continue; }
        if(it.type==="Phatic"){ _parts.push("❖o "+it.yv); _i2++; continue; }
        if(it.type==="BaseDecl"){ _parts.push("[base"+(it.num?it.num.value:"reset")+"]"); _i2++; continue; }
        if(it.type==="Reset"){ _mode="core"; _parts.push(self.form(it,[])); _i2++; continue; }
        if(_mode==="dynamic"){
          var _run=[]; while(_i2<_items.length && _isFormula(_items[_i2])){ _run.push(_items[_i2]); _i2++; }
          var _outs=self._renderDynamicRun(_run);
          for(var _r=0;_r<_outs.length;_r++) _parts.push("[dynamic] "+_outs[_r]);
          continue;
        }
        var _s=self.form(it,[]);
        if(it.type!=="Domain"){ var _pp=self.iotaPresup(it); if(_pp.length) _s=_pp.join(" ∧ ")+" ∧ "+_s; }
        _parts.push(_s); _i2++;
      }
      return _parts.join("  ;  ");
    }
    // single node: try formula, else term
    var s;
    try { s=this.form(ast,[]); } catch(e){ s="«err»"; }
    if(s && s.indexOf("«")===0){ try{ s=this.term(ast,[]); }catch(e2){ s="?"; } }
    if(this.free && this.free.size) s += " 〔open formula: "+Array.from(this.free).join(",")+"; no truth value〕";
    return s;
  };

  function logic(ast, opts){ var L=new Logic(opts); return L.text(ast); }

  var api={parse:parse,parseTerm:parseTerm,format:fmt,tokenize:tokenize,classify:classify,logic:logic};
  if(typeof module!=="undefined"&&module.exports){module.exports=api;}
  global.InfloraParser=api;
})(typeof globalThis!=="undefined"?globalThis:this);
