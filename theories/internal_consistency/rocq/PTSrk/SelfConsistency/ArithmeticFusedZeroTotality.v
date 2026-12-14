(** Rank-zero joint subject/classifier replacement for every genuine
    normalized typing in every covered input frame. The full finite table
    induction has no structural gate or recursive-computation premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticFiniteSetActions ArithmeticInductionSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax
 ArithmeticFiniteLeastRelation ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure ArithmeticHornClosureLaws
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax
 ArithmeticFusedTypingClosure ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameInvariant
 ArithmeticFusedZeroFrameInduction ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroStructuralClauses.
Module ArithmeticFusedZeroTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameInvariant.ArithmeticFusedZeroFrameInvariant ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Definition full G V R m T n x (H:derives G (program_at ArithmeticFusedTypingClosure.critical V R m T n x)):
 derives G (program_at program V R m T n x).
Proof. rewrite ArithmeticFusedTypingClosure.layout;apply ArithmeticFusedTypingClosure.append_right,ArithmeticFusedTypingClosure.append_left;exact H. Defined.
Definition closed G F T (M:ready G F) (P:provider G F) (B:derives G (Le (data F) (box F))) (R:derives G (candidate F T)):
 derives G (ArithmeticPositiveClosureSyntax.closed (ArithmeticFusedTypingClosure.relation ArithmeticFusedTypingClosure.critical (origin F)) T (Succ (normal_bound (origin F)))).
Proof.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 match goal with |-derives ?K _=>assert (mv:move G K Datatypes.S) by (intros X HX;do 3 apply under;apply renaming;exact HX) end.
 pose (F':=rename_family Datatypes.S F). pose (O:=origin F').
 pose proof (ready_at _ _ _ mv F M) as M'. pose proof (next _ _ _ mv F P) as P'.
 pose proof (mv _ B) as B';cbn [rename_formula] in B';rewrite data_rename in B'.
 pose proof (mv _ R) as R';rewrite candidate_rename in R'.
 match goal with |-derives ?K _=>assert (part:derives K (program_at ArithmeticFusedTypingClosure.critical (normal_bound O) (syntax_table O)
 (Succ (syntax_bound O)) (shift_term T) (Succ (normal_bound O)) (Var 0))) end.
 { rewrite program_self;apply here. }
 pose proof (full _ _ _ _ _ _ _ part) as all.
 assert (member_bound:derives _ (Le (Succ (Var 0)) (Succ (normal_bound O)))) by (apply under,here).
 pose proof (ArithmeticFiniteLeastRelation.least_closed _ _ _ _ (normal_model _ O (M' origin_model))) as original.
 unfold program_at in all;rewrite ArithmeticHornClosureLaws.instance_formula in all.
 pose proof (ArithmeticRememberedClosure.original_head _ (ArithmeticFusedTypingClosure.relation program O) (normal_table O) (property F')
 (shift_term T) (Succ (normal_bound O)) (Var 0) original R' member_bound all) as original_bit.
 pose proof (and_intro _ _ _ member_bound original_bit) as observed.
 eapply (ArithmeticRememberedClosure.install _ (ArithmeticFusedTypingClosure.relation program O) (normal_table O) (property F')
 (shift_term T) (Succ (normal_bound O)) (Var 0) original R' member_bound all).
 exact (ArithmeticRelativeHornCases.run _ _ _ _ _ _ _ _ _ (ArithmeticFusedZeroStructuralClauses.critical _ F' _ _ M' P' B' R' observed) part).
Defined.
Definition gate G F (M:ready G F) (P:provider G F) (B:derives G (Le (data F) (box F))):derives G (ArithmeticFusedZeroFrameInduction.gate F).
Proof.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?K _=>assert (mv:move G K Datatypes.S) by (intros X HX;do 2 apply under;apply renaming;exact HX) end.
 unfold ArithmeticPositiveActions.insert;rewrite ArithmeticFusedTypingClosure.relation_rename.
 eapply (closed _ (rename_family Datatypes.S F)).
 - exact (ready_at _ _ _ mv F M).
 - exact (next _ _ _ mv F P).
 - pose proof (mv _ B) as H;cbn [rename_formula] in H;rewrite data_rename in H;exact H.
 - unfold candidate.
   match goal with |-derives (?X::?K) ?Z=>replace X with Z;[apply here|] end.
   unfold ArithmeticInductionSyntax.insert;rewrite ArithmeticRememberedInvariant.remember_rename,property_rename;reflexivity.
Defined.
Definition total G O S a (M:ready G (layout O S a)) (H:supplied G O S a) v k C t A
 (B:forall i,i<15->derives G (Le (v i) (box (layout O S a))))
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal (layout O S a)) k t))
 (E:derives G (state (layout O S a) v k C)):
 derives G (result (layout O S a) k C t A (v 12) (v 13) (v 14)).
Proof.
 pose (F:=layout O S a).
 eapply (ArithmeticFusedZeroFrameActions.use G F v k C t A B);[|exact E|exact N].
 exact (ArithmeticFusedZeroFrameInduction.at_typing G F k C t A M (gate G F M (construct G O S a M H) (H DataBox)) T).
Defined.
Definition at_frame G F (M:ready G F) (P:provider G F) (BX:derives G (Le (data F) (box F))) v k C t A
 (B:forall i,i<15->derives G (Le (v i) (box F)))
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k t))
 (E:derives G (state F v k C)):
 derives G (result F k C t A (v 12) (v 13) (v 14)).
Proof.
 eapply (ArithmeticFusedZeroFrameActions.use G F v k C t A B);[|exact E|exact N].
 exact (ArithmeticFusedZeroFrameInduction.at_typing G F k C t A M (gate G F M P BX) T).
Defined.
Definition total_scoped G O S a (M:ready G (layout O S a)) (H:supplied_scoped G O S a) v k C t A
 (B:forall i,i<15->derives G (Le (v i) (box (layout O S a))))
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal (layout O S a)) k t))
 (E:derives G (state (layout O S a) v k C)):
 derives G (result (layout O S a) k C t A (v 12) (v 13) (v 14)).
Proof.
 pose (F:=layout O S a).
 eapply (ArithmeticFusedZeroFrameActions.use G F v k C t A B);[|exact E|exact N].
 exact (ArithmeticFusedZeroFrameInduction.at_typing G F k C t A M (gate G F M (construct_scoped G O S a M H) (H DataBox)) T).
Defined.
End ArithmeticFusedZeroTotality.
Print Assumptions ArithmeticFusedZeroTotality.gate.
Print Assumptions ArithmeticFusedZeroTotality.total.
Print Assumptions ArithmeticFusedZeroTotality.total_scoped.
Print Assumptions ArithmeticFusedZeroTotality.at_frame.
