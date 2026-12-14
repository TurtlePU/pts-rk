(** Eliminate exactly the child witnesses named by a signed instruction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticEquality ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSignedSubstitution Require Export Answer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Record job:=Job{mode:bool;depth:term;key:term;lhs:term;rhs:term}.
Definition mapj f j:=Job(mode j)(f(depth j))(f(key j))(f(lhs j))(f(rhs j)).
Definition ticket e j:=answer e(mode j)(depth j)(key j)(lhs j)(rhs j).
Definition ready e j u:=And(Le u(price e))(And(written e(mode j)(depth j)u(lhs j)(rhs j))(trace e(key j)u)).
Lemma ready_ren e j u f:rename_formula f(ready e j u)=ready(act(rn f)e)(mapj(rn f)j)(rn f u).
Proof. unfold ready,price,written,trace,Rewrite.row;cbn[rename_formula];rewrite !fact_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition found G e f js v:=forall i j,nth_error js i=Some j->derives G(ready(act(rn f)e)(mapj(rn f)j)(v i)).
Lemma flatten G e j u f g:derives G(ready(act(rn g)(act(rn f)e))(mapj(rn g)(mapj(rn f)j))u)->
 derives G(ready(act(rn(fun i=>g(f i)))e)(mapj(rn(fun i=>g(f i)))j)u).
Proof. unfold ready,price,written,trace,RoundLogic.mapped,mapj;cbn[mode depth key lhs rhs];rewrite !ArithmeticEquality.rename_term_comp;trivial. Qed.
Theorem gather js:forall G e Z,(forall i j,nth_error js i=Some j->derives G(ticket e j))->
 (forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall v,found J e f js v->derives J(rename_formula f Z))->derives G Z.
Proof. induction js as [|j js ih];intros G e Z avail go.
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z).
   assert(m:ArithmeticSourceModelWitnesses.extends G G(fun i=>i))by(intros A h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
   apply(go G _ m(fun _=>Zero));intros [|i] q h;discriminate.
 - eapply(ih G e Z);[intros i q h;exact(avail(S i)q h)|]. intros J f m v seen.
   pose proof(m _ (avail 0 j eq_refl))as a;unfold ticket in a;rewrite answer_ren in a.
   eapply(take _ _ _ _ _ _ _ _ a);intros I g mv w small row tr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   assert(comp:ArithmeticSourceModelWitnesses.extends G I(fun i=>g(f i)))by(intros A h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mv _ (m _ h))).
   apply(go I _ comp(fun i=>match i with 0=>w|S i=>rn g(v i)end)).
   intros [|i] p match0;cbn[nth_error]in match0.
   + injection match0 as <-;apply flatten;exact(and_intro _ _ _ small(and_intro _ _ _ row tr)).
   + pose proof(mv _ (seen i _ match0))as part;rewrite ready_ren in part;apply flatten;exact part.
Qed.
