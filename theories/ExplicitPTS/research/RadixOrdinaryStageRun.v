From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryStage.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryJob RadixOrdinaryExprRun RadixOrdinaryPointRun RadixOrdinaryLift RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition word {U:Set} p:=rename E(@RadixOrdinaryExprRun.word U p).
Definition store {U:Set} t:=rename E(@RadixOrdinaryExprRun.store U t).
Definition exp {U:Set} e:=rename E(@RadixOrdinaryExprRun.input U e).
Definition recp {U:Set} e:=rename E(@RadixOrdinaryExprRun.recipe_graph U(RadixOrdinaryExprRun.material e)).
Definition ids {U:Set} e:=rename E(@RadixOrdinaryExprRun.id_term U e).
Definition sizeword {U:Set} e:=@word U(RadixOrdinaryExprRun.size_word e).
Definition cl:=RadixOrdinaryExprRun.known_closed.
Definition arg {U:Set} a:=@word U(RadixOrdinaryExprRun.raw a).
Definition result {U:Set} e t z(o:term label U):=equation(node(E(RadixOrdinaryExpr.C(RadixOrdinaryExpr.Values(cl e))))[store t;store z;recp e;ids e;sizeword e])o.
Lemma word_g {U V:Set} p(f:U->term label V):sub_term f(@word U p)=word p.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ E(fun X=>@RadixOrdinaryExprRun.word X p));intros;apply RadixOrdinaryExprRun.word_g. Qed.
Lemma store_g {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ E(fun X=>@RadixOrdinaryExprRun.store X t));intros;apply RadixOrdinaryExprRun.store_g. Qed.
Lemma fixed_ {U V:Set} e(f:U->term label V):sub_term f(@exp U e)=exp e /\sub_term f(@recp U e)=recp e /\sub_term f(@ids U e)=ids e.
Proof. destruct e;cbn [exp recp ids RadixOrdinaryExprRun.input RadixOrdinaryExprRun.recipe_graph RadixOrdinaryExprRun.material RadixOrdinaryExprRun.id_term RadixOrdinaryExpr.c rename sub_term map];pose proof(@word_g U V)as G;unfold word in G;rewrite !G;auto. Qed.
Lemma eval {U:Set} w f t z a(o:term label U):RadixOrdinaryExprRun.valid w f t z a->exists n,RadixBackendWire.path pos table(get(exp a)(store t)(store z)o)n n(result a t z o) /\ n<=10*w+35*f+78.
Proof. intro Fit;destruct(@RadixOrdinaryExprRun.evaluate unit w f t z a(var tt)Fit)as[d[P Cst]];pose proof(@RadixBackendWire.transferred _ _ _ _ E(fun _:unit=>o)RadixOrdinaryExpr.pos pos RadixOrdinaryExpr.table table(fun _=>eq_refl)older _ _ _ _ P)as Run;
 change(RadixBackendWire.path pos table(get(sub_term(fun _:unit=>o)(exp a))(sub_term(fun _:unit=>o)(store t))(sub_term(fun _:unit=>o)(store z))o)d d
 (equation(node(E(RadixOrdinaryExpr.C(RadixOrdinaryExpr.Values(cl a))))[sub_term(fun _:unit=>o)(store t);sub_term(fun _:unit=>o)(store z);sub_term(fun _:unit=>o)(recp a);sub_term(fun _:unit=>o)(ids a);sub_term(fun _:unit=>o)(word(RadixOrdinaryExprRun.size_word a))])o))in Run;
 destruct(@fixed_ unit U a(fun _:unit=>o))as[X[Y Z]];rewrite X,Y,Z,!store_g,word_g in Run;exists d;auto. Qed.
Definition judged {U:Set} m a b synth t z(o:term label U):=equation m(c(Sized(cl b))[synth;store t;store z;recp a;ids a;sizeword a;recp b;ids b;sizeword b;o]).
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Lemma ordinary {U:Set} w f t z a b m synth(o:term label U):RadixOrdinaryExprRun.valid w f t z a->RadixOrdinaryExprRun.valid w f t z b->exists n,
 RadixBackendWire.path pos table(get(exp a)(store t)(store z)(c Next[exp b;m;synth;o]))n n(judged m a b synth t z o) /\n<=20*w+70*f+158.
Proof. intros A B;destruct(@eval U w f t z a(c Next[exp b;m;synth;o])A)as[n[P Cp]];destruct(@eval U w f t z b(c Both[m;recp a;ids a;sizeword a;synth;o])B)as[h[Q Cq]];
 eexists;split;[eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Q|fire]|lia]. Qed.
Definition applyto {U:Set} a:=@c U Beta[recp a;ids a;sizeword a].
Lemma applied {U:Set} w f t z a v b synth(o:term label U):let one:=RadixOrdinaryExprRun.One v in RadixOrdinaryExprRun.valid w f t z a->RadixOrdinaryExprRun.present w f t z v->RadixOrdinaryExprRun.valid w f t z b->exists n,
 RadixBackendWire.path pos table(get(exp a)(store t)(store z)(c Arg[arg v;exp b;synth;o]))n n(judged(applyto one)a b synth t z o) /\n<=30*w+105*f+237.
Proof. intros one A V B;set(m:=@applyto U one);
 destruct(@eval U w f t z a(c Arg[arg v;exp b;synth;o])A)as[n[P Cp]];destruct(@eval U w f t z one(c ArgBack[exp b;recp a;ids a;sizeword a;synth;o])V)as[h[Q Cq]];
 destruct(@eval U w f t z b(c Both[m;recp a;ids a;sizeword a;synth;o])B)as[k[R Cr]];eexists;split;[eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Q|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact R|fire]|lia]. Qed.
Inductive source:Set:=Weaken(local:bool)(j:list bool)(a:RadixOrdinaryExprRun.row)|Product(a b:RadixOrdinaryExprRun.row)|Substitute(a v:RadixOrdinaryExprRun.row)|Erase(a:RadixOrdinaryExprRun.row)(unused:list bool).
Definition descriptor s:=match s with Weaken true _ _=>RadixOrdinaryJob.Local|Weaken false _ _=>RadixOrdinaryJob.Global|Product _ _=>RadixOrdinaryJob.Product|Substitute _ _=>RadixOrdinaryJob.Applied|Erase _ _=>RadixOrdinaryJob.Erased end.
Definition first s:=match s with Weaken _ j _=>j|Product a _|Substitute a _|Erase a _=>RadixOrdinaryExprRun.raw a end.
Definition second s:=match s with Weaken _ _ a|Product _ a|Substitute _ a=>RadixOrdinaryExprRun.raw a|Erase _ y=>y end.
Definition src s:=match s with Weaken _ _ a|Substitute a _|Erase a _=>RadixOrdinaryExprRun.One a|Product a b=>RadixOrdinaryExprRun.Two a b end.
Definition pair b:=match b with RadixOrdinaryExprRun.One _=>false|RadixOrdinaryExprRun.Two _ _=>true end.
Definition mode {U:Set} s b:=match s with Weaken _ j _=>@c U Shift[word j]|Product _ _=>c(if pair b then Same else CitedProduct)[]|Substitute _ v=>applyto(RadixOrdinaryExprRun.One v)|Erase _ _=>c(if pair b then Same else Fast)[]end.
Definition destination {U:Set} b:=match b with RadixOrdinaryExprRun.One x=>node(J RadixOrdinaryJob.Raw)[@arg U x]|RadixOrdinaryExprRun.Two x y=>node(J RadixOrdinaryJob.Virtual)[arg x;arg y]end.
Definition begin_ {U:Set} s b synth t z(o:term label U):=equation(node(J(RadixOrdinaryJob.Source(descriptor s)))[word(first s);word(second s)])(node(J RadixOrdinaryJob.Start)[destination b;synth;store t;store z;o]).
Definition launched {U:Set} s b synth t z(o:term label U):=start(descriptor s)(pair b)(word(first s))(word(second s))(exp b)synth(store t)(store z)o.
Lemma launch {U:Set} s b synth t z(o:term label U):RadixBackendWire.path pos table(begin_ s b synth t z o)3 3(launched s b synth t z o).
Proof. destruct s,b;try destruct local;do 2(eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|]);fire. Qed.
Definition good w f t z s:=RadixOrdinaryExprRun.valid w f t z(src s) /\match s with Substitute _ v=>RadixOrdinaryExprRun.present w f t z v|Erase _ y=>length y<=w|Weaken _ j _=>length j=w|_=>True end.
Lemma discard {U:Set} p(a b:term label U):RadixBackendWire.path pos table(equation(word p)(drop a b))(1+length p)(1+length p)(equation a b).
Proof. induction p;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHp]]. Qed.
Theorem issue {U:Set} w f t z s b synth(o:term label U):good w f t z s->RadixOrdinaryExprRun.valid w f t z b->exists n,
 RadixBackendWire.path pos table(begin_ s b synth t z o)n n(judged(mode s b)(src s)b synth t z o) /\ n<=31*w+105*f+241.
Proof. intros[A B]T;assert(P:exists d,RadixBackendWire.path pos table(launched s b synth t z o)d d(judged(mode s b)(src s)b synth t z o) /\d<=31*w+105*f+238).
 { destruct s as[l j a|a y|a v|a y].
   - destruct(@ordinary U w f t z(RadixOrdinaryExprRun.One a)b(c Shift[word j])synth o A T)as[d[P Cst]];exists d;split;[destruct l;exact P|lia].
   - destruct(@ordinary U w f t z(RadixOrdinaryExprRun.Two a y)b(c(if pair b then Same else CitedProduct)[])synth o A T)as[d[P Cst]];exists d;split;[exact P|lia].
   - destruct(@applied U w f t z(RadixOrdinaryExprRun.One a)v b synth o A B T)as[d[P Cst]];exists d;split;[exact P|lia].
   - destruct(@ordinary U w f t z(RadixOrdinaryExprRun.One a)b(c(if pair b then Same else Fast)[])synth o A T)as[d[P Cst]];exists((1+length y)+d);split;[eapply RadixBackendWire.link;[apply discard|exact P]|cbn in B;lia]. }
 destruct P as[d[P Cst]];exists(3+d);split;[eapply RadixBackendWire.link;[apply launch|exact P]|lia]. Qed.
Print Assumptions issue.
