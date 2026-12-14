(** Fixed syntax, selection and target observers for a whole substitution.
    The two argument operations use one original argument under all binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticRankStampBudget ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionResult ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSourceModelWitnesses.
Module ArithmeticRankedSubstitutionFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation one:=(Succ Zero).
Definition dst (p:fs) i:=match i with 0=>p 4|1=>p 5|2=>p 6|_=>Succ (p 7) end.
Definition allowed (p:fs):=And (Or (Eq (p 12) Zero) (Eq (p 12) one)) (Imp (Eq (p 12) one) (Le (p 10) (p 9))).
Definition sizes (p:fs):=And (Le (p 0) (p 8)) (And (Le (p 7) (p 8)) (And (Le (p 9) (p 8)) (And (Le (p 11) (p 8)) (Le one (p 8))))).
Definition image (p:fs) m x:=fact (p 5) (p 4) (p 9) m x (p 11) (p 10) (p 12).
Record resources G (p:fs):=Resources {
 target_model:derives G (model_at (dst p));scope_model:derives G (raw (p 7) (p 6) (Succ (p 7)));
 operation_model:derives G (raw (p 13) (p 14) (Succ(p 13)));
 selection_model:derives G (ArithmeticSelectedStampProgram.model (p 18) (p 21) (Succ(p 20)) (p 19));
 selection_original:derives G (raw (p 20) (p 21) (Succ (p 20)));
 numeric:derives G (sizes p);capacity:derives G (Le (ArithmeticRankStampBudget.carrier (p 8) (p 7)) (p 4));
 safe_argument:derives G (allowed p);
 get_argument:forall K f,ext G K f->forall j m x,derives K (shifted (ren f p) j x)->derives K (scoped (ren f p) m x)->derives K (image (ren f p) m x);
 next_argument:forall K f,ext G K f->forall j x y,derives K (Le (Succ j) (ren f p 0))->derives K (shifted (ren f p) j x)->
  derives K (check (ren f p 14) (Succ(ren f p 13)) Shift [Zero;x;y])->derives K (shifted (ren f p) (Succ j) y)}.
Arguments target_model {G p} _.
Arguments scope_model {G p} _.
Arguments operation_model {G p} _.
Arguments selection_model {G p} _.
Arguments selection_original {G p} _.
Arguments numeric {G p} _.
Arguments capacity {G p} _.
Arguments safe_argument {G p} _.
Arguments get_argument {G p} _.
Arguments next_argument {G p} _.
Lemma carrier_rename B T f:rename_term f (ArithmeticRankStampBudget.carrier B T)=ArithmeticRankStampBudget.carrier (rename_term f B) (rename_term f T).
Proof. unfold ArithmeticRankStampBudget.carrier;cbn [rename_term];rewrite ArithmeticCallEnvelope.level_rename,ArithmeticRawExponentBudget.exponent_rename;reflexivity. Qed.
Definition lift G p K f (m:ext G K f) (R:resources G p):resources K (ren f p).
Proof.
 constructor.
 - pose proof (m _ (target_model R)) as h;unfold model_at in h;rewrite model_rename in h;exact h.
 - pose proof (m _ (scope_model R)) as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h.
 - pose proof (m _ (operation_model R)) as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h.
 - pose proof (m _ (selection_model R)) as h;rewrite ArithmeticSelectedStampProgram.model_rename in h;exact h.
 - pose proof (m _ (selection_original R)) as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h.
 - exact (m _ (numeric R)).
 - pose proof (m _ (capacity R)) as h;cbn [rename_formula] in h;rewrite carrier_rename in h;exact h.
 - exact (m _ (safe_argument R)).
 - intros J g b j n x off sc;pose (v:=ArithmeticRankedOccurrenceInduction.compose G K J f g m b).
   unfold shifted,scoped,ren in off,sc;rewrite !ArithmeticEquality.rename_term_comp in off,sc;repeat rewrite ArithmeticEquality.rename_term_comp in off;repeat rewrite ArithmeticEquality.rename_term_comp in sc;unfold image,ren;rewrite !ArithmeticEquality.rename_term_comp;exact (get_argument R J _ v j n x off sc).
 - intros J g b j x y H off sh;pose (v:=ArithmeticRankedOccurrenceInduction.compose G K J f g m b).
   unfold shifted,ren in off,H,sh|-*;rewrite !ArithmeticEquality.rename_term_comp in off,H,sh|-*;repeat rewrite ArithmeticEquality.rename_term_comp in off;repeat rewrite ArithmeticEquality.rename_term_comp in H;repeat rewrite ArithmeticEquality.rename_term_comp in sh;repeat rewrite ArithmeticEquality.rename_term_comp;exact (next_argument R J _ v j x y H off sh).
Defined.
Local Abbreviation mapping G k p s:=(ArithmeticRankedOccurrenceInduction.mapped G motive k p s).
Record state G p k (s:fs):=State {
 setup:resources G p;locals:forall i,i<arity k->derives G (Le (s i) (p 0));tests:derives G (constraints k s);
 source:derives G (entry p (s 0) (s 1) (ArithmeticRankedRedexCases.source k s) (stamp k s) (grade k s) (flag k));premises:data G k p s;children:mapping G k p s }.
Arguments setup {G p k s} _.
Arguments locals {G p k s} _.
Arguments tests {G p k s} _.
Arguments source {G p k s} _.
Arguments premises {G p k s} _.
Arguments children {G p k s} _.
Definition move G p k s K f (m:ext G K f) (F:state G p k s):state K (ren f p) k (ren f s).
Proof.
 destruct F as [R B C O D I];constructor;[exact (lift G p K f m R)|intros i e;exact (m _ (B i e))|destruct k as [[]|[]|[]];exact (m _ C)| | |].
 - pose proof (m _ O) as h;unfold entry in h;rewrite fact_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in h;exact h.
 - destruct k as [[]|[]|[]];cbn [data] in D|-*.
   1-2:pose proof (m _ D) as h;rewrite ArithmeticCheckerFacts.fact_rename in h;cbn [map] in h;rewrite ArithmeticRankStampShiftFrame.source_rename in h;exact h.
   all:destruct D as [a b];pose proof (m _ a) as h;pose proof (m _ b) as z;unfold left,right,entry in h,z;rewrite fact_rename in h,z;split;[exact h|exact z].
 - destruct k as [[]|[]|[]];try exact tt;destruct I as [a b];pose proof (m _ a) as ma;pose proof (m _ b) as mb;cbn [motive ArithmeticRankedOccurrenceInduction.test] in ma,mb;rewrite action_rename in ma,mb;split;[exact ma|exact mb|exact ma|exact mb|exact ma|exact mb|exact ma|exact mb].
Defined.
End ArithmeticRankedSubstitutionFrame.
Print Assumptions ArithmeticRankedSubstitutionFrame.move.
