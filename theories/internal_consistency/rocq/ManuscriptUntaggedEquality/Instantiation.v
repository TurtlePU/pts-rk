(** Substitution of a common operand in a signed equation between bodies.
    Abstract the given path, apply both ends to the operand, and contract.
    All three paths use the actual erased endpoints. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Sites.
From ManuscriptUntaggedEquality Require BetaSites.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews TypingRows.
From ManuscriptSourceSix Require SignedRows SignedApplication ChurchCongruence.
From AgreementIntegration Require AgreementApplication AgreementApplicationBudget.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation ap:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation sc R W n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation beta b u:=(unary EReduce(SignedRows.contraction dummy b u)).
Local Abbreviation red b u:=(SignedRows.redex dummy b u).
Definition limit B:=ArithmeticTermTowerBounds.iterate 640 B.
Lemma operator G S H W R V K n u s t b (old:derives G(six S H W R))(new:derives G(six V K W R))
 (raw:derives G(model W R(Succ W)))(scope:derives G(sc R W n u))
 (reserve:derives G(Le(SignedApplication.base S u)W))(space:derives G(Le(ChurchCongruence.shell S u)V))
 (child:derives G(answer S H b n s t)):
 derives G(answer V K(SignedApplication.cap S u)n(ap s u)(ap t u)).
Proof.
 eapply Sites.take;[exact child|];intros J f d m _ c;rewrite answer_ren,ChurchCongruence.cap_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ old)as O;pose proof(m _ new)as N;rewrite TypingViews.model_ren in O,N.
 pose proof(m _ raw)as M;rewrite model_rename in M. pose proof(m _ scope)as sc;rewrite fact_rename in sc.
 pose proof(m _ reserve)as rw;pose proof(m _ space)as sp;cbn[rename_formula]in rw,sp;rewrite ChurchCongruence.base_ren in rw;rewrite ChurchCongruence.shell_ren in sp.
 pose(E:=AgreementApplication.congruence J false _ _ _ _ _ _ (rn f u)(rn f n)d(rn f s)(rn f t) O N M(ChurchCongruence.includes _ _ _ _ sp)rw sp c sc).
 exact(SignedApplication.forget J(SignedApplication.frame(rn f V)(rn f K)(rn f R)(Succ(rn f W))(rn f n))(rn f S)_ d _ _ _
 E(Payment.within _ _ _ _ _ 1 c)(reflexive _ _)).
Qed.
Inductive action:=left_beta|right_beta|inverse|first_join|second_join.
Definition charge k n w s t x y d:=match k with
 |left_beta=>SignedRows.beta_cost n dummy s w x
 |right_beta=>SignedRows.beta_cost n dummy t w y
 |inverse=>SignedRows.price[n;beta s w;red s w;x]
 |first_join=>SignedRows.price[n;unary ESym(beta s w);d;x;red s w;red t w]
 |second_join=>SignedRows.price[n;binary ETrans(unary ESym(beta s w))d;beta t w;x;red t w;y] end.
Lemma price_sub xs f:subst_term f(SignedRows.price xs)=SignedRows.price(map(subst_term f)xs).
Proof. unfold SignedRows.price,SignedRows.seed;rewrite AgreementApplicationBudget.priced_sub,TypingRows.codes_sub;reflexivity. Qed.
Lemma contraction_sub A b u f:subst_term f(SignedRows.contraction A b u)=
 SignedRows.contraction(subst_term f A)(subst_term f b)(subst_term f u).
Proof. unfold SignedRows.contraction;rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma red_sub A b u f:subst_term f(SignedRows.redex A b u)=
 SignedRows.redex(subst_term f A)(subst_term f b)(subst_term f u).
Proof. unfold SignedRows.redex;rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Local Opaque SignedRows.price SignedRows.contraction SignedRows.redex binary unary.
Lemma charge_fits G B n w s t x y d k
 (fit:forall i,derives G(Le(SignedRows.regs[n;w;s;t;x;y;d]i)B)):derives G(Le(charge k n w s t x y d)(limit B)).
Proof.
 pose(p:=SignedRows.regs[n;w;s;t;x;y;d]);pose(T:=charge k(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)).
 assert(E:subst_term p T=charge k n w s t x y d).
 { destruct k;unfold T,charge,SignedRows.beta_cost;cbn[subst_term];
   rewrite !price_sub;cbn [map];repeat first[rewrite ArithmeticContextInsertionSyntax.binary_subst|
    rewrite ArithmeticTypedVariable.unary_subst|rewrite contraction_sub|rewrite red_sub];reflexivity. }
 rewrite <-E;eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound T G p B fit)|].
 apply ArithmeticTermTowerBounds.height_monotone;destruct k;abstract(vm_compute;lia).
Qed.
Theorem contract G B V H W R n w s t x y d (new:derives G(six V H W R))(room:derives G(Le(limit B)V))
 (fit:forall i,derives G(Le(SignedRows.regs[n;w;s;t;x;y;d]i)B))
 (ann:derives G(sc R W n dummy))(arg:derives G(sc R W n w))(ls:derives G(sc R W(Succ n)s))(rs:derives G(sc R W(Succ n)t))
 (l:derives G(fact R(Succ W)Substitute[Zero;w;s;x]))(r:derives G(fact R(Succ W)Substitute[Zero;w;t;y]))
 (edge:derives G(signed V H n d(red s w)(red t w))):derives G(answer V H V n x y).
Proof.
 pose(pay:=fun k=>transitive G _ _ _ (charge_fits G B n w s t x y d k fit)room).
 pose(left:=SignedRows.beta G V R _ H n dummy s w x new ann ls arg l(pay left_beta)).
 pose(right:=SignedRows.beta G V R _ H n dummy t w y new ann rs arg r(pay right_beta)).
 pose(back:=SignedRows.reverse G V R _ H n _ _ _ new left(pay inverse)).
 pose(mid:=SignedRows.join G V R _ H n _ _ _ _ _ new back edge(pay first_join)).
 pose(done:=SignedRows.join G V R _ H n _ _ _ _ _ new mid right(pay second_join)).
 eapply Sites.put;[exact(Payment.within _ _ _ _ _ 1 done)|exact done].
Qed.

From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
Lemma own_width G V H z n a b (D:derives G(answer V H z n a b)):derives G(answer V H V n a b).
Proof. eapply Sites.take;[exact D|];intros J f d m _ row;rewrite answer_ren.
 eapply Sites.put;[exact(Payment.within _ _ _ _ _ 1 row)|exact row]. Qed.
Theorem instantiate G S H A O P L V K W R n w s t x y p
 (old:derives G(six S H W R))(abs:derives G(six A O W R))(apps:derives G(six P L W R))(new:derives G(six V K W R))
 (raw:derives G(model W R(Succ W)))(ar:derives G(Le(SignedApplication.base S dummy)W))(aspace:derives G(Le(ChurchCongruence.shell S dummy)A))
 (opr:derives G(Le(SignedApplication.base A w)W))(ospace:derives G(Le(ChurchCongruence.shell A w)P))
 (grow:derives G(Le P V))(space:derives G(Le(limit(Add W P))V))
 (ann:derives G(sc R W n dummy))(arg:derives G(sc R W n w))(ls:derives G(sc R W(Succ n)s))(rs:derives G(sc R W(Succ n)t))
 (l:derives G(fact R(Succ W)Substitute[Zero;w;s;x]))(r:derives G(fact R(Succ W)Substitute[Zero;w;t;y]))
 (body:derives G(answer S H p(Succ n)s t)):derives G(answer V K V n x y).
Proof.
 pose(fn:=ChurchCongruence.abstract G S H R W A O n dummy p s t old abs raw ann ar aspace body).
 pose(path:=operator G A O W R P L n w (lam dummy s)(lam dummy t)_ abs apps raw arg opr ospace fn).
 pose(copied:=ChurchCongruence.copy G P L R(Succ W)V K n P _ _ apps new grow(own_width _ _ _ _ _ _ _ path)).
 eapply(Sites.take G V K P n (red s w)(red t w)_ copied);intros J f d m cap edge;rewrite answer_ren.
 pose proof(m _ new)as N;rewrite TypingViews.model_ren in N.
 pose proof(m _ space)as fee;cbn[rename_formula]in fee;unfold limit in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(m _ ls)as left;pose proof(m _ rs)as right;pose proof(m _ ann)as annotation;pose proof(m _ arg)as operand;
 pose proof(m _ l)as lc;pose proof(m _ r)as rc;rewrite fact_rename in left,right,annotation,operand,lc,rc.
 unfold signed in edge;cbn[rename_term]in fee;rewrite !BetaSites.red_ren in edge.
 refine(contract J (Add(rn f W)(rn f P)) _ _ _ _ _ _ _ _ _ _ d N fee _ annotation operand left right lc rc edge).
 intros [|[|[|[|[|[|[|i]]]]]]];first[
  eapply transitive;[first[exact(Payment.within _ _ _ _ _ 0 operand)|exact(Payment.within _ _ _ _ _ 1 operand)|
    exact(Payment.within _ _ _ _ _ 1 left)|exact(Payment.within _ _ _ _ _ 1 right)|
    exact(Payment.within _ _ _ _ _ 3 lc)|exact(Payment.within _ _ _ _ _ 3 rc)]|apply ArithmeticAdditionCancellation.extend_right]|
  exact(transitive _ _ _ _ cap(ArithmeticDigitBounds.extend_left _ _ _))|destruct i;apply zero].
Qed.
Print Assumptions instantiate.
