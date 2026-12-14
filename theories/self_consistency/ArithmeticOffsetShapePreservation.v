(** A retained offset preserves structural mass and sort payloads. Bounded
    induction constructs each predecessor offset and uses the original Shift
    preservation lemmas. The observation models do not bound the result code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherence
 ArithmeticOffsetShiftZero ArithmeticOffsetShiftTotality ArithmeticOffsetShiftEnvelopes
 ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortShift.
Module ArithmeticOffsetShapePreservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module O:=ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Module N:=ArithmeticBoundedTermNodes.ArithmeticBoundedTermNodes.
Module S:=ArithmeticWorkerBodySortSupport.ArithmeticWorkerBodySortSupport.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Record parameters:=Parameters {offsets:O.parameters; source_bound:term; source:term;
 depth:term; cutoff:term; subject:term; node_bound:term; nodes:term; mass:term;
 support_bound:term; support:term; payload:term}.
Definition map0 f P:=Parameters (O.map_parameters f (offsets P)) (f (source_bound P)) (f (source P))
 (f (depth P)) (f (cutoff P)) (f (subject P)) (f (node_bound P)) (f (nodes P)) (f (mass P))
 (f (support_bound P)) (f (support P)) (f (payload P)).
Definition ren f:=map0 (rename_term f).
Definition sub f:=map0 (subst_term f).
Definition up0 n:=ren (fun i=>n+i).
Lemma ren_up P n f:ren (lift_many n f) (up0 n P)=up0 n (ren f P).
Proof. destruct P;unfold up0,ren,map0;cbn;f_equal;first [apply O.up_parameters_rename|apply ArithmeticBoundedClauseSyntax.up_rename]. Qed.
Lemma sub_up P n f:sub (lifts n f) (up0 n P)=up0 n (sub f P).
Proof. destruct P;unfold sub,up0,ren,map0;cbn;f_equal;first [apply O.up_parameters_subst|apply ArithmeticGroundHornSyntax.lifted_up]. Qed.
Lemma assign P n a:sub (ArithmeticLocalAssignments.assign n a) (up0 n P)=P.
Proof. destruct P;unfold sub,up0,ren,map0;cbn;f_equal;first [apply O.parameters_assign|apply ArithmeticLocalAssignments.assign_up]. Qed.
Lemma inst0 P t:sub (replace_zero t) (ren Datatypes.S P)=P.
Proof. destruct P;unfold sub,ren,map0;cbn;f_equal;first [apply O.parameters_inst|apply instantiate_shift_term]. Qed.
Lemma next0 P:sub next_subst (ren Datatypes.S P)=ren Datatypes.S P.
Proof. destruct P;unfold sub,ren,map0;cbn;f_equal;try apply next_shift.
 unfold O.rename_parameters,O.subst_parameters;rewrite O.map_parameters_compose;apply O.map_parameters_ext;apply next_shift. Qed.
Definition shape P u:=And (N.entry (node_bound P) (nodes P) (mass P) u)
 (S.fact (support_bound P) (support P) (payload P) u).
Lemma shape_ren P u f:rename_formula f (shape P u)=shape (ren f P) (rename_term f u).
Proof. unfold shape;cbn [rename_formula];rewrite N.entry_rename,S.fact_rename;reflexivity. Qed.
Lemma shape_sub P u f:subst_formula f (shape P u)=shape (sub f P) (subst_term f u).
Proof. unfold shape;cbn [subst_formula];rewrite N.entry_subst,S.fact_subst;reflexivity. Qed.
Definition models P:=And (O.conditions (offsets P))
 (And (ArithmeticCheckerFacts.model (source_bound P) (source P) (Succ (source_bound P)))
 (And (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (O.offset_bound (offsets P)))
 (And (Le (cutoff P) (depth P)) (And (fact (source P) (Succ (source_bound P)) Scope [depth P;subject P])
 (And (ArithmeticTermNodesProgram.model (node_bound P) (nodes P))
 (And (Le (ArithmeticTermNodesProgram.query (O.completion_bound (offsets P)) (mass P)) (node_bound P))
 (And (S.model (support_bound P) (support P))
 (Le (S.query (payload P) (O.completion_bound (offsets P))) (support_bound P))))))))).
Lemma models_ren P f:rename_formula f (models P)=models (ren f P).
Proof. unfold models;cbn [rename_formula];rewrite O.conditions_rename,ArithmeticCheckerFacts.model_rename,
 ArithmeticOffsetShiftEnvelopes.limit_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticTermNodesProgram.model_rename,S.model_rename.
 unfold ArithmeticTermNodesProgram.query,S.query;rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition point P d u:=Imp (O.renamed (offsets P) (cutoff P) d (subject P) u) (shape P u).
Definition range P d:=alls 1 (O.offset_bound (offsets P)) (point (up0 1 P) (up 1 d) (Var 0)).
Definition at_offset P d:=Imp (Le d (source_bound P)) (range P d).
Definition property P:=at_offset (ren Datatypes.S P) (Var 0).
Lemma point_ren P d u f:rename_formula f (point P d u)=point (ren f P) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite O.renamed_rename,shape_ren;reflexivity. Qed.
Lemma point_sub P d u f:subst_formula f (point P d u)=point (sub f P) (subst_term f d) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite O.renamed_subst,shape_sub;reflexivity. Qed.
Lemma range_ren P d f:rename_formula f (range P d)=range (ren f P) (rename_term f d).
Proof. unfold range;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,ren_up,
 ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma range_sub P d f:subst_formula f (range P d)=range (sub f P) (subst_term f d).
Proof. unfold range;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_up,
 ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_sub P d f:subst_formula f (at_offset P d)=at_offset (sub f P) (subst_term f d).
Proof. unfold at_offset;cbn [subst_formula];rewrite range_sub;reflexivity. Qed.
Lemma property_inst P d:inst d (property P)=at_offset P d.
Proof. unfold property,inst;rewrite at_sub,inst0;reflexivity. Qed.
Lemma property_next P:subst_formula next_subst (property P)=at_offset (ren Datatypes.S P) (Succ (Var 0)).
Proof. unfold property;rewrite at_sub,next0;reflexivity. Qed.
Lemma at_bounded P d:bounded (at_offset P d).
Proof. apply bounded_imp;[constructor|apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|]].
 apply bounded_and;[apply N.entry_bounded|apply S.fact_bounded]. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let Z:=constr:(and_right _ _ _ H) in field Z].
Definition use_range G P d u (ih:derives G (range P d))
 (sh:derives G (O.renamed (offsets P) (cutoff P) d (subject P) u)):derives G (shape P u).
Proof.
 assert (b:forall i,i<1->derives G (Le ((fun _=>u) i) (O.offset_bound (offsets P)))) by
 (intros i hi;exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G _ _ _ _ _ 3 sh)).
 pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>u) b ih) as h.
 rewrite point_sub,assign,ArithmeticLocalAssignments.assign_up in h;exact (imp_elim _ _ _ h sh).
Defined.
Definition zero_range G P (m:derives G (models P)) (initial:derives G (shape P (subject P))):derives G (range P Zero).
Proof.
 pose proof (push 1 (O.offset_bound (offsets P)) G _ m) as pm;unfold raise in pm;rewrite models_ren in pm.
 pose proof (push 1 (O.offset_bound (offsets P)) G _ initial) as pi;unfold raise in pi;rewrite shape_ren in pi.
 apply introduce,imp_intro.
 pose proof (ArithmeticOffsetShiftZero.zero_identity _ (offsets (up0 1 P)) (cutoff (up0 1 P))
   (subject (up0 1 P)) (Var 0) ltac:(apply under;field pm) (here _ _)) as eq.
 apply and_intro.
 - eapply N.transport;[apply symmetry;exact eq|apply under;field pi].
 - eapply ArithmeticWorkerBodySortShift.transport;[apply symmetry;exact eq|apply eq_reflexivity|apply under;field pi].
Defined.
Definition successor_point G P d u (m:derives G (models P)) (bd:derives G (Le (Succ d) (source_bound P)))
 (ih:derives G (range P d)) (sh:derives G (O.renamed (offsets P) (cutoff P) (Succ d) (subject P) u)):
 derives G (shape P u).
Proof.
 pose proof (renaming _ _ Datatypes.S m) as pm;rewrite models_ren in pm.
 pose proof (renaming _ _ Datatypes.S ih) as pi;rewrite range_ren in pi.
 pose proof (renaming _ _ Datatypes.S sh) as ps;rewrite O.renamed_rename in ps.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G (source_bound P) (source P)
   (O.offset_bound (offsets P)) (O.syntax_table (offsets P)) (O.offset_table (offsets P)) d (depth P) (cutoff P) (subject P)
   ltac:(field m) (O.original_model _ _ ltac:(field m)) (O.offset_model _ _ ltac:(field m))
   ltac:(field m) (ArithmeticCallBounds.forget_successor _ _ _ bd) ltac:(field m) ltac:(field m))|].
 unfold shift_formula;rewrite shape_ren.
 pose (q:=ren Datatypes.S P).
 match goal with |-derives ?J _=>
   assert (mid:derives J (O.renamed (offsets q) (cutoff q) (shift_term d) (subject q) (Var 0))) by (eapply and_right;eapply and_right;apply here);
   pose proof (use_range J q (shift_term d) (Var 0) (under _ _ _ pi) mid) as prior;
   pose proof (ArithmeticOffsetShiftCoherence.adjacent J (offsets q) (cutoff q) (shift_term d) (subject q) (Var 0) (shift_term u)
     ltac:(apply under;field pm) mid (under _ _ _ ps)) as step;
   pose proof (O.completion_model J (offsets q) ltac:(apply under;field pm)) as mc end.
 apply and_intro.
 - eapply N.shift;[exact mc|apply under;field pm|apply under;field pm|exact step|field prior].
 - eapply ArithmeticWorkerBodySortShift.bounded_preserve;
   [exact mc|apply under;field pm|field prior|exact step|apply reflexive|apply under;field pm].
Defined.
Definition successor_range G P d (m:derives G (models P)) (bd:derives G (Le (Succ d) (source_bound P)))
 (ih:derives G (range P d)):derives G (range P (Succ d)).
Proof.
 pose proof (push 1 (O.offset_bound (offsets P)) G _ m) as pm;unfold raise in pm;rewrite models_ren in pm.
 pose proof (push 1 (O.offset_bound (offsets P)) G _ bd) as pb.
 pose proof (push 1 (O.offset_bound (offsets P)) G _ ih) as pi;unfold raise in pi;rewrite range_ren in pi.
 apply introduce,imp_intro;eapply successor_point;[apply under;exact pm|apply under;exact pb|apply under;exact pi|apply here].
Defined.
Definition all_offsets G P (m:derives G (models P)) (initial:derives G (shape P (subject P))):derives G (All (property P)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;apply imp_intro;eapply zero_range;[relax m|relax initial]|].
 pose proof (renaming _ _ Datatypes.S m) as pm;rewrite models_ren in pm.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor_range;[relax pm|apply here|].
 eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,here].
Defined.
Definition preserve G P d u (m:derives G (models P)) (initial:derives G (shape P (subject P)))
 (bd:derives G (Le d (source_bound P))) (sh:derives G (O.renamed (offsets P) (cutoff P) d (subject P) u)):
 derives G (shape P u).
Proof. pose proof (all_elim G _ d (all_offsets G P m initial)) as ih;rewrite property_inst in ih.
 exact (use_range G P d u (imp_elim _ _ _ ih bd) sh). Defined.
End ArithmeticOffsetShapePreservation.
Print Assumptions ArithmeticOffsetShapePreservation.preserve.
