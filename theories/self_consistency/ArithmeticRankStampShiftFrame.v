(** A concrete source rule and its strict source induction hypotheses can be
    reused underneath the witnesses hidden by the original shift checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticClauseRenaming ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftSyntax ArithmeticRankStampShiftInstall.
Module ArithmeticRankStampShiftFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankStampShiftSyntax.ArithmeticRankStampShiftSyntax ArithmeticRankStampShiftInstall.ArithmeticRankStampShiftInstall.
Local Abbreviation fs:=(nat->term).
Lemma source_rename k s f:rename_term f (source k s)=source k (ren f s).
Proof. destruct k as [[]|[]|[]];first [apply ArithmeticArgumentPruning.unary_rename|apply binary_rename]. Qed.
Lemma stamp_rename k s f:rename_term f (stamp k s)=stamp k (ren f s).
Proof. destruct k as [[]|[]|[]];cbn [stamp grade binder_stamp app_stamp];rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma grade_rename k s f:rename_term f (grade k s)=grade k (ren f s).
Proof. destruct k as [[]|[]|[]];reflexivity. Qed.
Lemma flag_rename k f:rename_term f (flag k)=flag k.
Proof. destruct k as [[]|[]|[]];reflexivity. Qed.
Record state G (p:fs) k (s:fs) t:=State {
 models:setup G p;
 locals:forall i,i<arity k->derives G (Le (s i) (p 0));
 tests:derives G (constraints k s);
 premises:data G k (side p false) s;
 witness:derives G (entry (side p false) (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k));
 code:derives G (Eq (source k s) t);
 prior:derives G (before (property p) t)}.
Arguments models {G p k s t} _.
Arguments locals {G p k s t} _.
Arguments tests {G p k s t} _.
Arguments premises {G p k s t} _.
Arguments witness {G p k s t} _.
Arguments code {G p k s t} _.
Arguments prior {G p k s t} _.
Local Ltac carry m H :=let h:=fresh in pose proof (m _ H) as h;unfold left,right,entry in h|-*;rewrite fact_rename in h;exact h.
Definition lift G p k s t K f (m:forall H,derives G H->derives K (rename_formula f H)) (F:state G p k s t):state K (ren f p) k (ren f s) (rename_term f t).
Proof.
 destruct F as [M B T D W E I];constructor.
 - exact (ArithmeticRankStampShiftInstall.lift G p K f m M).
 - intros i e;exact (m _ (B i e)).
 - destruct k as [[]|[]|[]];exact (m _ T).
 - destruct k as [[]|[]|[]];cbn [data] in D|-*.
   1-2:pose proof (m _ D) as h;rewrite ArithmeticCheckerFacts.fact_rename in h;cbn [map] in h;rewrite source_rename in h;exact h.
   all:destruct D as [a b];split;[carry m a|carry m b].
 - pose proof (m _ W) as h;unfold entry in h;rewrite fact_rename,source_rename,stamp_rename,grade_rename,flag_rename in h;exact h.
 - pose proof (m _ E) as h;cbn [rename_formula] in h;rewrite source_rename in h;exact h.
 - pose proof (m _ I) as h;rewrite before_rename,property_rename in h;exact h.
Defined.
End ArithmeticRankStampShiftFrame.
Print Assumptions ArithmeticRankStampShiftFrame.lift.
