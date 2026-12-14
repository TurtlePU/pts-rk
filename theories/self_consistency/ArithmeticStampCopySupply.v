(** Construct the complete rank observer and the bounded replacement stamp.
    Slots 22--27 contain the argument rank observer, depth and cap; 28--36
    contain the body cap, depth, term, stamp, grade, flag, cutoff, destination
    depth and raw result. The two input observers can be independent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftSupply ArithmeticRankedCapWidening ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionModels ArithmeticRankedSubstitutionEntry ArithmeticRankedSubstitutionBudget ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticRankedSubstitutionSupply ArithmeticRankedOccurrenceInduction ArithmeticStampCopyEntry ArithmeticStampCopyStorage ArithmeticStampCopyProgram ArithmeticStampCopyResult.
Module ArithmeticStampCopySupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBudget.ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionSupply.ArithmeticRankedSubstitutionSupply.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cmodel:=ArithmeticStampCopyProgram.model.
Definition extended (p:fs) Z C i:=match i with 37=>ArithmeticStampCopyStorage.cost (table p (p 22) Z)|38=>C|_=>table p (p 22) Z i end.
Definition copy_cap p:=ArithmeticStampCopyStorage.cost (table p (p 22) Zero).
Definition copy_graph (p:fs) C:=cmodel (copy_cap p) (p 14) (Succ (p 13)) C.
Definition joint (p:fs) Z C:=ArithmeticStampCopyResult.output (extended p Z C) (p 34) (p 30) (p 31) (p 35) (p 36) (p 32) (p 33).
Lemma cap_rename p f:rename_term f (copy_cap p)=copy_cap (ren f p).
Proof. unfold copy_cap,ArithmeticStampCopyStorage.cost,ArithmeticStampCopyStorage.scalar,ArithmeticStampCopyProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term table];rewrite cost_rename;reflexivity. Qed.
Lemma graph_rename p C f:rename_formula f (copy_graph p C)=copy_graph (ren f p) (rename_term f C).
Proof. unfold copy_graph;rewrite ArithmeticStampCopyProgram.model_rename,cap_rename;reflexivity. Qed.
Lemma ext_rename p Z C f i:ren f (extended p Z C) i=extended (ren f p) (rename_term f Z) (rename_term f C) i.
Proof. unfold extended;destruct (Nat.eq_dec i 37) as [->|a];[apply cap_rename|];destruct (Nat.eq_dec i 38) as [->|b];[reflexivity|];pose proof (table_rename p (p 22) Z f i) as H;do 39 (destruct i as [|i];[first [exact H|congruence]|]);exact H. Qed.
Lemma joint_rename p Z C f:rename_formula f (joint p Z C)=joint (ren f p) (rename_term f Z) (rename_term f C).
Proof. unfold joint;rewrite ArithmeticStampCopyResult.output_rename;apply ArithmeticStampCopyResult.output_ext;intro i;apply ext_rename. Qed.
Definition with_tables G p P Z C T (F:source G p P) (ZM:derives G (graph p (p 22) Z)) (CM:derives G (copy_graph p C)) (TM:derives G (wide p T)):derives G (joint p Z C).
Proof.
 destruct F as [c b sc m0 a acap h0 sm ss sb sel sel0 hsel rm op qm dest];set (q:=extended p Z C).
 eapply (ArithmeticStampCopyEntry.different_caps G q P (p 22) (p 23) (p 24) (p 25) T (p 27) (p 26) (p 28) (p 29) (p 30) (p 31) (p 32) (p 33) (p 34) (p 35) (p 36));
 [constructor;[exact CM|apply reflexive]| |exact c|exact b|exact sc|exact m0|exact a|exact acap|exact TM|apply ArithmeticDigitBounds.extend_left|exact sm|exact ss|exact sb|exact hsel|exact op|exact dest].
 constructor;[exact ZM|exact qm|exact rm|exact sel|exact sel0|apply numbers|apply ArithmeticAdditionCancellation.extend_right|].
 apply and_intro;[exact (flag_cases G (arg p) _ _ _ _ _ _ m0 a)|exact h0].
Qed.
Theorem at_target G p P Z C (F:source G p P) (M:derives G (graph p (p 22) Z)) (CM:derives G (copy_graph p C)):derives G (joint p Z C).
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (ArithmeticRankedCapWidening.cap (p 22) (p 9)) (p 24) (p 25))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here J D)) as t end.
 unfold shift_formula;rewrite joint_rename;eapply (with_tables _ (ren S p) (ArithmeticOffsetSubstitutionSetup.rename_parameters S P) (shift_term Z) (shift_term C) (Var 0));[exact (lift G p P _ S m F)|pose proof (m _ M) as q;rewrite ArithmeticRankedSubstitutionBudget.graph_rename in q;exact q|pose proof (m _ CM) as q;rewrite graph_rename in q;exact q|unfold shift_term in t;rewrite ArithmeticRankedCapWidening.cap_rename in t;exact t].
Qed.
Local Opaque copy_cap ArithmeticRankedSubstitutionBudget.cost ArithmeticStampCopyStorage.cost.
Definition allocate_copy G V R m X (use:forall K f C,ext G K f->
 derives K (cmodel (rename_term f V) (rename_term f R) (rename_term f m) C)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticStampCopyProgram.exists_model G V R m)|];match goal with |-derives (?D::?J) _=>exact (use (D::J) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G D) (and_right (D::J) _ _ (here J D))) end. Defined.
Theorem fresh_copy G p P Z X (F:source G p P) (M:derives G (graph p (p 22) Z))
 (use:forall K f C,ext G K f->derives K (copy_graph (ren f p) C)->derives K (joint (ren f p) (rename_term f Z) C)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (allocate_copy G (copy_cap p) (p 14) (Succ(p 13)) X);intros K f C v cm;rewrite cap_rename in cm.
 eapply (use K f C v);[exact cm|].
 apply (at_target K (ren f p) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P) (rename_term f Z) C);[exact (lift G p P K f v F)|pose proof (v _ M) as z;rewrite ArithmeticRankedSubstitutionBudget.graph_rename in z;exact z|exact cm].
Qed.
Definition both G p P Z X (F:source G p P) (M:derives G (graph p (p 22) Z))
 (use:forall K f C,ext G K f->derives K (graph (ren f p) (rename_term f (p 22)) (rename_term f Z))->derives K (copy_graph (ren f p) C)->derives K (joint (ren f p) (rename_term f Z) C)->derives K (rename_formula f X)):derives G X.
Proof. eapply (fresh_copy G p P Z X F M);intros K f C v H J;eapply (use K f C v);[pose proof (v _ M) as z;rewrite ArithmeticRankedSubstitutionBudget.graph_rename in z;exact z|exact H|exact J]. Defined.
Theorem fresh G p P X (F:source G p P)
 (use:forall K f Z,ext G K f->derives K (graph (ren f p) (rename_term f (p 22)) Z)->
 (forall Y (receive:forall J h C,ext K J h->derives J (graph (ren h (ren f p)) (rename_term h (rename_term f (p 22))) (rename_term h Z))->derives J (copy_graph (ren h (ren f p)) C)->derives J (joint (ren h (ren f p)) (rename_term h Z) C)->derives J (rename_formula h Y)),derives K Y)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (cost p (p 22)) (p 6) (Succ(p 7)))|].
 match goal with |-derives (?D::?J) _=>pose (v:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here J D)) as zm end.
 unfold shift_term in zm;rewrite cost_rename in zm;apply (use _ S (Var 0) v);[exact zm|].
 intros Y receive;exact (both _ (ren S p) (ArithmeticOffsetSubstitutionSetup.rename_parameters S P) (Var 0) Y (lift G p P _ S v F) zm receive).
Qed.
End ArithmeticStampCopySupply.
Print Assumptions ArithmeticStampCopySupply.fresh.
