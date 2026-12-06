(** Uniform price of untagging. The surplus in a physical pair pays for
    both inserted zero ranks, even when products are nested. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceCoherence Require Export Untagged.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticDecoration Require Import Storage TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticCallEnvelope
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDigitBounds ArithmeticBoundedDigitSubstitution
 ArithmeticDomainSyntax ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Definition width W:=Add W (Exp (ArithmeticCallEnvelope.level 3 (Storage.exponent W))).
Lemma width_sub W s:st s(width W)=width(st s W).
Proof. unfold width,Storage.exponent;cbn [st];rewrite ArithmeticCallEnvelope.level_subst;reflexivity. Qed.
Definition ready W H x z:=And(Untagged.row(width W)H x z)(Storage.paid x z).
Definition result W H x:=BEx(width W)(ready(shift_term W)(shift_term H)(shift_term x)(Var 0)).
Lemma ready_sub W H x z s:subst_formula s(ready W H x z)=ready(st s W)(st s H)(st s x)(st s z).
Proof. unfold ready,Untagged.row,Storage.paid;cbn [subst_formula];rewrite fact_subst;cbn [map st];rewrite width_sub;reflexivity. Qed.
Lemma result_sub W H x s:subst_formula s(result W H x)=result(st s W)(st s H)(st s x).
Proof. unfold result,BEx;cbn [subst_formula];rewrite !ArithmeticDigitSubstitution.lift_shift,width_sub,ready_sub,
 !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma result_ren W H x f:rename_formula f(result W H x)=result(rn f W)(rn f H)(rn f x).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,result_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma ready_ren W H x z f:rename_formula f(ready W H x z)=ready(rn f W)(rn f H)(rn f x)(rn f z).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,ready_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma put G W H x z (ok:derives G(ready W H x z)):derives G(result W H x).
Proof. apply(ex_intro _ _ z);unfold inst;cbn [subst_formula];rewrite ready_sub,!instantiate_shift_term;apply and_intro;
 [exact(Payment.within _ _ _ _ _ 1 (and_left _ _ _ ok))|exact ok]. Qed.
Lemma view G W H x Z (ok:derives G(result W H x))
 (use:forall J f,mv G J f->forall z,derives J(ready(rn f W)(rn f H)(rn f x)z)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact ok|]. apply(use _ _ (ArithmeticSourceModelWitnesses.under_binder G _) (Var 0)). eapply and_right;apply here. Qed.
Lemma head_room G W x z (X:derives G(Le x W))(Z:derives G(Storage.paid x z)):
 derives G(Le(invoke Code[x;z])(width W)).
Proof. eapply transitive;[|apply ArithmeticDigitBounds.extend_left]. apply(ArithmeticCallEnvelope.call_bound _ _ Code [x;z]);
 [apply Storage.room|split;[apply Storage.raw,X|split;[eapply Storage.grow;eassumption|exact tt]]]. Qed.
Local Ltac before:=first [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|
 apply reflexive|apply successor_right;before].
Local Ltac write_wire :=
 first [lazymatch goal with
 | |- derives _ (Storage.paid _ (binary ?k _ _))=>apply Storage.binary_cell;[cbn [tag_number];lia|write_wire|write_wire]
 | |- derives _ (Storage.paid _ (unary ?k _))=>apply Storage.unary_cell;[cbn [tag_number];lia|write_wire]
 | |- derives _ (Storage.paid _ (nc 0))=>apply Storage.leaf with (t:=NZero);cbn [tag_number];lia end
 |lazymatch goal with H:derives ?G (Storage.paid ?c ?z) |- derives ?G (Storage.paid ?p ?z) =>
   exact(Storage.grow G c p z ltac:(before) H) end].
Lemma node_paid G k x y u v (bin:In k [pi;lambda;app])
 (U:derives G(Storage.paid x u))(V:derives G(Storage.paid y v)):
 derives G(Storage.paid (form k x y)(Untagged.target k u v)).
Proof.
 destruct k;try solve[exfalso;clear -bin;cbn [In] in bin;intuition discriminate].
 all:eapply Storage.grow with (x:=Storage.steps 7 (Add x y));
 [eapply transitive;[apply Storage.pair_space;lia|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]|
 cbv beta iota zeta delta [Storage.steps Untagged.target form TypingProgram.prod TypingProgram.ap TypingProgram.sort];write_wire].
Qed.
Lemma leaf_exact G W H k x y (is_leaf:In k [universe;index])(M:derives G(Untagged.table(width W)H))
 (B:derives G(Le(form k x y)W)):derives G(ready W H(form k x y)(form k x y)).
Proof.
 destruct k;try solve[exfalso;cbn [In] in is_leaf;intuition discriminate].
 all:apply and_intro;[|apply Storage.raw,reflexive].
 all:lazymatch type of B with derives _ (Le (form ?k _ _) _) =>
  eapply (Untagged.install _ _ _ k (fun i=>nth i [x] Zero) M) end;
 [intros [|i];[eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact B]|destruct i;apply zero]
 |exact tt|apply head_room;[exact B|apply Storage.raw,reflexive]].
Qed.
Lemma leaf G W H k x y (is_leaf:In k [universe;index])(M:derives G(Untagged.table(width W)H))
 (B:derives G(Le(form k x y)W)):derives G(result W H(form k x y)).
Proof. apply(put _ _ _ _ (form k x y));apply leaf_exact;assumption. Qed.
Lemma join_exact G W H k x y u v (bin:In k [pi;lambda;app])(M:derives G(Untagged.table(width W)H))
 (B:derives G(Le(form k x y)W))(L:derives G(ready W H x u))(R:derives G(ready W H y v)):derives G(ready W H(form k x y)(Untagged.target k u v)).
Proof.
 pose(P:=node_paid G k x y u v bin (and_right _ _ _ L)(and_right _ _ _ R)).
 pose(l:=and_left _ _ _ L);pose(r:=and_left _ _ _ R).
 apply and_intro;[|exact P].
 pose(a:=fun i=>nth i [x;y;u;v] Zero).
 assert(small:forall i,derives G(Le(a i)(width W))) by
  (intros [|[|[|[|i]]]];first [exact(Payment.within _ _ _ _ _ 0 l)|exact(Payment.within _ _ _ _ _ 1 l)|
  exact(Payment.within _ _ _ _ _ 0 r)|exact(Payment.within _ _ _ _ _ 1 r)|destruct i;apply zero]).
 destruct k;try solve[exfalso;clear -bin;cbn [In] in bin;intuition discriminate].
 all:lazymatch type of B with derives _ (Le (form ?k _ _) _) =>
  eapply(Untagged.install _ _ _ k a M small) end;[exact(l,(r,tt))|apply head_room;assumption].
Qed.
Lemma join G W H k x y u v (bin:In k [pi;lambda;app])(M:derives G(Untagged.table(width W)H))
 (B:derives G(Le(form k x y)W))(L:derives G(ready W H x u))(R:derives G(ready W H y v)):derives G(result W H(form k x y)).
Proof. apply(put _ _ _ _ (Untagged.target k u v));apply join_exact;assumption. Qed.
Print Assumptions node_paid.
Print Assumptions join.
