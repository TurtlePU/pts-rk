(** Construct the complete rank observer and the bounded replacement stamp.
    Slots 22--27 contain the argument rank observer, depth and cap; 28--36
    contain the body cap, depth, term, stamp, grade, flag, cutoff, destination
    depth and raw result. The two input observers can be independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftSupply ArithmeticRankedCapWidening ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionModels ArithmeticRankedSubstitutionEntry ArithmeticRankedSubstitutionBudget ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticRankedSubstitutionSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBudget.ArithmeticRankedSubstitutionBudget.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition arg (p:fs) i:=match i with 0=>p 22|1=>p 23|2=>p 24|_=>p 25 end.
Definition wide p T:=model (ArithmeticRankedCapWidening.cap (p 22) (p 9)) (p 24) (p 25) T.
Definition post (p:fs) Z:=output (table p (p 22) Z) (p 35) (p 36) (p 32) (p 33).
Lemma wide_rename p T f:rename_formula f (wide p T)=wide (ren f p) (rename_term f T).
Proof. unfold wide;rewrite model_rename,ArithmeticRankedCapWidening.cap_rename;reflexivity. Qed.
Lemma post_rename p Z f:rename_formula f (post p Z)=post (ren f p) (rename_term f Z).
Proof. unfold post;rewrite output_rename;apply output_ext;intro i;apply table_rename. Qed.
Record source G (p:fs) P:=Source {
 family:derives G (ArithmeticOffsetSubstitutionSetup.conditions P);
 source_room:derives G (Le (p 0) (ArithmeticOffsetSubstitutionSetup.source_bound P));
 scope_argument:derives G (check (ArithmeticOffsetSubstitutionSetup.source_table P) (Succ (ArithmeticOffsetSubstitutionSetup.source_bound P)) Scope [p 26;p 17]);
 arg_model:derives G (model_at (arg p));arg_stamp:derives G (entry (arg p) (p 27) (p 26) (p 17) (p 11) (p 10) (p 12));arg_cap:derives G (Le (p 27) (p 9));lambda_cap:derives G (Imp (Eq (p 12) (Succ Zero)) (Le (p 10) (p 9)));
 body_model:derives G (model_at p);body_stamp:derives G (entry p (p 28) (p 29) (p 30) (p 31) (p 32) (p 33));body_cap:derives G (Le (p 28) (p 9));
 select_model:derives G (ArithmeticSelectedStampProgram.model (p 18) (p 21) (Succ(p 20)) (p 19));select_original:derives G (raw (p 20) (p 21) (Succ (p 20)));
 occurrence:derives G (chosen p (p 29) (p 34) (p 30) (p 31));
 raw_model:derives G (raw (p 13) (p 14) (Succ (p 13)));
 operation:derives G (replaced p (p 34) (p 17) (p 30) (p 36));scope_model:derives G (raw (p 7) (p 6) (Succ(p 7)));
 destination:derives G (scoped p (p 35) (p 36))}.
Definition lift G p P K f (m:ext G K f) (F:source G p P):source K (ren f p) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
Proof.
 destruct F as [c b sc m0 a acap h0 sm ss sb sel sel0 hsel rm op qm dest];constructor.
 - pose proof (m _ c) as v;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in v;exact v.
 - exact (m _ b).
 - pose proof (m _ sc) as v;rewrite ArithmeticCheckerFacts.fact_rename in v;exact v.
 - pose proof (m _ m0) as v;unfold model_at in v;rewrite model_rename in v;exact v.
 - pose proof (m _ a) as v;unfold entry in v;rewrite fact_rename in v;exact v.
 - exact (m _ acap).
 - exact (m _ h0).
 - pose proof (m _ sm) as v;unfold model_at in v;rewrite model_rename in v;exact v.
 - pose proof (m _ ss) as v;unfold entry in v;rewrite fact_rename in v;exact v.
 - exact (m _ sb).
 - pose proof (m _ sel) as v;rewrite ArithmeticSelectedStampProgram.model_rename in v;exact v.
 - pose proof (m _ sel0) as v;rewrite ArithmeticCheckerFacts.model_rename in v;exact v.
 - pose proof (m _ hsel) as v;unfold chosen in v;rewrite ArithmeticSelectedStampProgram.selected_rename in v;exact v.
 - pose proof (m _ rm) as v;rewrite ArithmeticCheckerFacts.model_rename in v;exact v.
 - pose proof (m _ op) as v;unfold replaced in v;rewrite ArithmeticCheckerFacts.fact_rename in v;exact v.
 - pose proof (m _ qm) as v;rewrite ArithmeticCheckerFacts.model_rename in v;exact v.
 - pose proof (m _ dest) as v;unfold scoped in v;rewrite ArithmeticCheckerFacts.fact_rename in v;exact v.
Defined.
Definition with_tables G p P Z T (F:source G p P) (ZM:derives G (graph p (p 22) Z)) (TM:derives G (wide p T)):derives G (post p Z).
Proof.
 destruct F as [c b sc m0 a acap h0 sm ss sb sel sel0 hsel rm op qm dest];set (q:=table p (p 22) Z).
 eapply (ArithmeticRankedSubstitutionEntry.different_caps G q P (p 22) (p 23) (p 24) (p 25) T (p 27) (p 26) (p 28) (p 29) (p 30) (p 31) (p 32) (p 33) (p 34) (p 35) (p 36));
 [|exact c|exact b|exact sc|exact m0|exact a|exact acap|exact TM|apply ArithmeticDigitBounds.extend_left|exact sm|exact ss|exact sb|exact hsel|exact op|exact dest].
 constructor;[exact ZM|exact qm|exact rm|exact sel|exact sel0|apply numbers|apply ArithmeticAdditionCancellation.extend_right|].
 apply and_intro;[exact (flag_cases G (arg p) _ _ _ _ _ _ m0 a)|exact h0].
Qed.
Theorem at_target G p P Z (F:source G p P) (M:derives G (graph p (p 22) Z)):derives G (post p Z).
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (ArithmeticRankedCapWidening.cap (p 22) (p 9)) (p 24) (p 25))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here J D)) as t end.
 unfold shift_formula;rewrite post_rename;eapply (with_tables _ (ren S p) (ArithmeticOffsetSubstitutionSetup.rename_parameters S P) (shift_term Z) (Var 0));[exact (lift G p P _ S m F)|pose proof (m _ M) as q;rewrite graph_rename in q;exact q|unfold shift_term in t;rewrite ArithmeticRankedCapWidening.cap_rename in t;exact t].
Qed.
Theorem fresh G p P X (F:source G p P) (use:forall K f Z,ext G K f->derives K (graph (ren f p) (rename_term f (p 22)) Z)->derives K (post (ren f p) Z)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (cost p (p 22)) (p 6) (Succ(p 7)))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_right _ _ _ (here J D)) as t end.
 unfold shift_term in t;rewrite cost_rename in t;eapply (use _ S (Var 0) m);[exact t|eapply (at_target _ (ren S p) (ArithmeticOffsetSubstitutionSetup.rename_parameters S P));[exact (lift G p P _ S m F)|exact t]].
Qed.
End ArithmeticRankedSubstitutionSupply.
Print Assumptions ArithmeticRankedSubstitutionSupply.fresh.
