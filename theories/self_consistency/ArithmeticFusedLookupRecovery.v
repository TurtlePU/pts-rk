(** Recover every lookup at a bounded physical context in the fixed small
    observer. The helper model is constructed and eliminated internally;
    recovery and the resulting insertion map work at every cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticOriginalModelExistence ArithmeticFusedContextRecovery ArithmeticFusedLookupIndex
 ArithmeticContextLookupRecovery ArithmeticContextLookupModelSyntax ArithmeticFusedFutureAnchor
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetInsertion ArithmeticOffsetLookupSyntax ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetSubstitutionSyntax ArithmeticIndexOffset.
Module ArithmeticFusedLookupRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation mb:=ArithmeticFusedContextRecovery.capacity.
Local Abbreviation floor:=ArithmeticFusedFutureAnchor.floor.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation ctx B R n X:=(fact R (Succ B) Context [n;X]).
Local Abbreviation get B R X i A:=(fact R (Succ B) Lookup [X;i;A]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition input P data n X:=And (ctx (Q.out_bound P) (Q.out_original P) n X)
 (And (Le (invoke Context [n;X]) data) (Le (floor data) (Q.scope_bound P))).
Definition point P X i A:=Imp (get (Q.out_bound P) (Q.out_original P) X i A)
 (get (Q.scope_bound P) (Q.scope_table P) X i A).
Definition lookups P X:=alls 2 (Q.out_bound P) (point (Q.up_parameters 2 P) (up 2 X) (Var 1) (Var 0)).
Definition result P n X:=And (ctx (Q.scope_bound P) (Q.scope_table P) n X) (lookups P X).
Lemma input_ren P data n X f:rename_formula f (input P data n X)=
 input (Q.rename_parameters f P) (rn f data) (rn f n) (rn f X).
Proof. unfold input;cbn [rename_formula];rewrite fact_rename,ArithmeticCallSyntax.invoke_rename,ArithmeticFusedFutureAnchor.floor_ren;reflexivity. Qed.
Lemma point_ren P X i A f:rename_formula f (point P X i A)=point (Q.rename_parameters f P) (rn f X) (rn f i) (rn f A).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_sub P X i A f:subst_formula f (point P X i A)=point (Q.subst_parameters f P) (sb f X) (sb f i) (sb f A).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma lookups_ren P X f:rename_formula f (lookups P X)=lookups (Q.rename_parameters f P) (rn f X).
Proof. unfold lookups;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,Q.up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma lookups_sub P X f:subst_formula f (lookups P X)=lookups (Q.subst_parameters f P) (sb f X).
Proof. unfold lookups;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,Q.up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma result_ren P n X f:rename_formula f (result P n X)=result (Q.rename_parameters f P) (rn f n) (rn f X).
Proof. unfold result;cbn [rename_formula];rewrite fact_rename,lookups_ren;reflexivity. Qed.
Lemma result_sub P n X f:subst_formula f (result P n X)=result (Q.subst_parameters f P) (sb f n) (sb f X).
Proof. unfold result;cbn [subst_formula];rewrite fact_subst,lookups_sub;reflexivity. Qed.
Lemma result_bounded P n X:bounded (result P n X).
Proof. apply bounded_and;[apply fact_bounded|apply alls_bounded,bounded_imp;apply fact_bounded]. Qed.
Definition compact G P data n X R (m:derives G (valid P)) (h:derives G (input P data n X))
 (mr:derives G (model (mb data) R (Succ (mb data)))):derives G (ctx (mb data) R n X).
Proof. eapply ArithmeticFusedContextRecovery.recover;
 [exact (ArithmeticTypingOffsetModels.target_original _ _ m)|exact mr|apply reflexive|field h|field h]. Defined.
Definition recover_compact G P data n X R i A (m:derives G (valid P))
 (room:derives G (Le (floor data) (Q.scope_bound P)))
 (mr:derives G (model (mb data) R (Succ (mb data)))) (c:derives G (ctx (mb data) R n X))
 (l:derives G (get (Q.out_bound P) (Q.out_original P) X i A)):
 derives G (get (Q.scope_bound P) (Q.scope_table P) X i A).
Proof.
 pose proof (ArithmeticTypingOffsetModels.target_original _ _ m) as mt.
 assert (hc:derives G (ctx (Q.out_bound P) (Q.out_original P) n X)).
 { eapply ArithmeticModelCarrier.original_fact;[|exact mr|exact mt|exact c].
   eapply transitive;[|exact (ArithmeticTypingOffsetInsertion.scope_target _ _ m)].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room]. }
 eapply ArithmeticContextLookupRecovery.recover;
 [exact mr|exact (ArithmeticTypingOffsetModels.scope_original _ _ m)|exact mt
 | |exact (ArithmeticTypingOffsetInsertion.scope_target _ _ m)|exact c| |exact l].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact room].
 - eapply ArithmeticFusedLookupIndex.bound;[exact mt|exact hc|exact l].
Defined.
Definition from_compact G P data n X R (m:derives G (valid P))
 (room:derives G (Le (floor data) (Q.scope_bound P)))
 (mr:derives G (model (mb data) R (Succ (mb data)))) (c:derives G (ctx (mb data) R n X)):
 derives G (result P n X).
Proof.
 apply and_intro.
 - eapply ArithmeticModelCarrier.original_fact;[|exact mr|exact (ArithmeticTypingOffsetModels.scope_original _ _ m)|exact c].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room].
 - pose proof (push 2 (Q.out_bound P) G _ m) as mm;unfold raise in mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
   pose proof (push 2 (Q.out_bound P) G _ room) as rr;unfold raise in rr;cbn [rename_formula] in rr;rewrite ArithmeticFusedFutureAnchor.floor_ren in rr.
   pose proof (push 2 (Q.out_bound P) G _ mr) as rm;unfold raise in rm;rewrite model_rename,ArithmeticFusedContextRecovery.capacity_rename in rm.
   pose proof (push 2 (Q.out_bound P) G _ c) as cc;unfold raise in cc;rewrite fact_rename in cc;cbn [rename_term] in cc;rewrite ArithmeticFusedContextRecovery.capacity_rename in cc.
   apply introduce,imp_intro;eapply (recover_compact _ (Q.up_parameters 2 P) (up 2 data) (up 2 n) (up 2 X) (up 2 R));
   [apply under;exact mm|apply under;exact rr|apply under;exact rm|apply under;exact cc|apply here].
Defined.
Definition from_model G P data n X R (m:derives G (valid P)) (h:derives G (input P data n X))
 (mr:derives G (model (mb data) R (Succ (mb data)))):derives G (result P n X).
Proof. eapply from_compact;[exact m|field h|exact mr|exact (compact _ _ _ _ _ _ m h mr)]. Defined.
Definition construct G P data n X (m:derives G (valid P)) (h:derives G (input P data n X)):
 derives G (result P n X).
Proof.
 pose proof (renaming _ _ S m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (renaming _ _ S h) as hh;rewrite input_ren in hh.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (mb data) (Succ (mb data)))|].
 unfold shift_formula;rewrite result_ren;eapply from_model;[apply under;exact mm|apply under;exact hh|].
 match goal with |-derives (?w::?J) _=>pose proof (and_right _ _ _ (here J w)) as mr;
 unfold shift_term in mr;cbn [rename_term] in mr;rewrite ArithmeticFusedContextRecovery.capacity_rename in mr;exact mr end.
Defined.
Definition use G P X i A (h:derives G (lookups P X)) (l:derives G (get (Q.out_bound P) (Q.out_original P) X i A)):
 derives G (get (Q.scope_bound P) (Q.scope_table P) X i A).
Proof.
 pose (f:=fun j=>match j with 0=>A|_=>i end).
 assert (hb:forall j,j<2->derives G (Le (f j) (Q.out_bound P))).
 { intros [|j] hj;unfold f;apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ Lookup [X;i;A] 2 l)|exact (field_bound _ _ _ Lookup [X;i;A] 1 l)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ f hb h) as take.
 rewrite point_sub,Q.parameters_assign,!ArithmeticLocalAssignments.assign_up in take.
 exact (imp_elim _ _ _ take l).
Defined.
Definition map_point G P D X k d i A j V (h:derives G (lookups P X))
 (map:derives G (ArithmeticOffsetLookupSyntax.mapped (Q.substitutions P) (Q.scope_bound P) (Q.scope_table P)
   (Q.out_bound P) (Q.out_original P) D X k d))
 (bd:derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound (Q.substitutions P))))
 (l:derives G (get (Q.scope_bound P) (Q.scope_table P) D i A))
 (ij:derives G (ArithmeticIndexOffset.offset k d i j))
 (sh:derives G (ArithmeticOffsetSubstitutionSyntax.offset (Q.substitutions P) k d A V)):
 derives G (get (Q.scope_bound P) (Q.scope_table P) X j V).
Proof. apply (use _ P _ _ _ h);eapply ArithmeticOffsetLookupSyntax.use_map;[exact map|exact bd|exact l|exact ij|exact sh]. Defined.
End ArithmeticFusedLookupRecovery.
Print Assumptions ArithmeticFusedLookupRecovery.construct.
Print Assumptions ArithmeticFusedLookupRecovery.map_point.
