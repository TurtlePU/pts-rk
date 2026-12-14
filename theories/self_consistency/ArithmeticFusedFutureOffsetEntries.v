(** A single fixed family of observers is enough for every permitted offset
    of a rank-zero or rank-one substitution entry. Both outputs are computed by their
    original operations. Lambda classification is inherited from the source
    entry through the actual shifts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticCallSyntax ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticFactTransport ArithmeticModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda
 ArithmeticWorkerConstructionSetup ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentCoherenceSyntax
 ArithmeticOffsetEnvironmentBridge ArithmeticOffsetEnvironmentTotality ArithmeticOffsetEnvironmentZero ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftZero
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureEnvironmentStep ArithmeticFusedFutureLookupStep ArithmeticFusedZeroReentry.
Module ArithmeticFusedFutureOffsetEntries.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation ws:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation normalenv:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation want:=ArithmeticOffsetEnvironmentBridge.output.
Local Abbreviation off:=ArithmeticOffsetSubstitutionSyntax.offset.
Local Abbreviation Qscope Q n t:=(ArithmeticCheckerFacts.fact (ArithmeticOffsetSubstitutionSetup.source_table Q) (Succ (ArithmeticOffsetSubstitutionSetup.source_bound Q)) Scope [n;t]).
Local Abbreviation Jscope J k t:=(ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) Scope [k;t]).
Local Abbreviation raw J u v:=(ArithmeticCheckerFacts.fact (syntax_table J) (Succ (syntax_bound J)) Shift [Zero;u;v]).
Local Abbreviation one:=(Succ Zero).
Record frame:=Frame {work:ArithmeticWorkerConstructionSetup.parameters; maps:ArithmeticOffsetEnvironmentSetup.parameters;
 offsets:ArithmeticOffsetSubstitutionSetup.parameters; observer:ArithmeticHereditaryNormalSetup.parameters; budget:term;height:term; depth:term;
 arity:term; env:term; idx:term; decl:term; image:term; classifier:term}.
Definition action f P:=Frame (ArithmeticWorkerConstructionSetup.map_parameters f (work P)) (ArithmeticOffsetEnvironmentSetup.map_parameters f (maps P))
 (ArithmeticOffsetSubstitutionSetup.map_parameters f (offsets P)) (map_parameters f (observer P)) (f (budget P)) (f (height P)) (f (depth P))
 (f (arity P)) (f (env P)) (f (idx P)) (f (decl P)) (f (image P)) (f (classifier P)).
Definition ren f:=action (rename_term f).
Definition sub f:=action (subst_term f).
Definition lift a:=ren (fun x=>a+x).
Lemma action_compose P f g:action f (action g P)=action (fun t=>f (g t)) P.
Proof. destruct P;unfold action;cbn [work maps offsets observer budget height depth arity env idx decl image classifier];rewrite ArithmeticWorkerConstructionSetup.map_parameters_compose,ArithmeticOffsetEnvironmentSetup.map_parameters_compose,ArithmeticOffsetSubstitutionSetup.map_parameters_compose,map_parameters_compose;reflexivity. Qed.
Lemma action_ext P f g (H:forall t,f t=g t):action f P=action g P.
Proof. unfold action;f_equal;first [apply ArithmeticWorkerConstructionSetup.map_parameters_ext,H|apply ArithmeticOffsetEnvironmentSetup.map_parameters_ext,H|apply ArithmeticOffsetSubstitutionSetup.map_parameters_ext,H|apply map_parameters_ext,H|apply H]. Qed.
Lemma identity P:action (fun t=>t) P=P.
Proof. destruct P;unfold action;cbn [work maps offsets observer budget height depth arity env idx decl image classifier];rewrite ArithmeticWorkerConstructionSetup.map_parameters_identity,ArithmeticOffsetEnvironmentSetup.map_parameters_identity,ArithmeticOffsetSubstitutionSetup.map_parameters_identity,map_parameters_identity;reflexivity. Qed.
Lemma lift_ren a P f:ren (ArithmeticClauseRenaming.lift_many a f) (lift a P)=lift a (ren f P).
Proof. unfold lift,ren;rewrite !action_compose;apply action_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma lift_sub a P f:sub (ArithmeticGroundHornSyntax.lifts a f) (lift a P)=lift a (sub f P).
Proof. unfold lift,ren,sub;rewrite !action_compose;apply action_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma inst_frame P t:sub (replace_zero t) (ren Datatypes.S P)=P.
Proof. unfold sub,ren;rewrite action_compose;transitivity (action (fun x=>x) P);[apply action_ext;intro x;apply instantiate_shift_term|apply identity]. Qed.
Lemma assign_frame P a f:sub (ArithmeticLocalAssignments.assign a f) (lift a P)=P.
Proof. unfold lift,sub,ren;rewrite action_compose;transitivity (action (fun x=>x) P);[apply action_ext;intro x;apply ArithmeticLocalAssignments.assign_up|apply identity]. Qed.
Lemma next_frame P:sub next_subst (ren Datatypes.S P)=ren Datatypes.S P.
Proof. unfold sub,ren;rewrite action_compose;apply action_ext;intro x;apply ArithmeticOrderDeductions.next_shift. Qed.
Local Abbreviation K P:=(ws (work P)).
Local Abbreviation GT:=ArithmeticTypedEnvironmentSyntax.get.
Local Abbreviation fixed:=ArithmeticFusedFutureEnvironmentStep.fixed.
Local Abbreviation lb:=ArithmeticOffsetEnvironmentSetup.map_bound.
Local Abbreviation qb:=ArithmeticOffsetSubstitutionSetup.offset_bound.
Local Abbreviation js:=ArithmeticOffsetSubstitutionSetup.raw_source_bound.
Local Abbreviation get_head m:=(ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [m;m;m]).
Definition ready P:=let J:=observer P in let L:=maps P in let Q:=offsets P in let m:=budget P in
 And (fixed (work P) L J m) (And (ArithmeticOffsetSubstitutionSetup.conditions Q)
 (And (Le (js Q) (syntax_bound J)) (And (Le (get_head m) (worker_bound (K P)))
 (And (Le (Add (depth P) (height P)) m) (And (Le (height P) (ArithmeticOffsetEnvironmentSetup.base_bound L))
 (And (Le (height P) (ArithmeticOffsetSubstitutionSetup.source_bound Q)) (And (Le (lb L) m)
 (And (Le (arity P) m) (And (Le (decl P) m) (Le (idx P) m)))))))))).
Lemma ready_ren P g:rename_formula g (ready P)=ready (ren g P).
Proof. unfold ready,fixed,get_head,ArithmeticHereditaryProgram.query;cbn [rename_formula rename_term];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,ArithmeticOffsetEnvironmentSetup.conditions_rename,ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,ArithmeticFusedRankOneReplaySyntax.room_ren,ArithmeticOffsetSubstitutionSetup.conditions_rename,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.

Module Core.
Section ByMode.
Variables (lookups high:bool).
Definition rank:term:=if high then one else Zero.
Definition sufficient P:=if high then ready P else And (ready P) (ArithmeticFusedZeroReentry.reserve (K P) (budget P)).
Lemma sufficient_ren P g:rename_formula g (sufficient P)=sufficient (ren g P).
Proof. unfold sufficient;destruct high;[exact (ready_ren P g)|].
 change (And (rename_formula g (ready P)) (rename_formula g (ArithmeticFusedZeroReentry.reserve (K P) (budget P)))=
 And (ready (ren g P)) (ArithmeticFusedZeroReentry.reserve (K (ren g P)) (budget (ren g P)))).
 rewrite ready_ren,ArithmeticFusedZeroReentry.reserve_rename;reflexivity. Qed.
Definition base_ready G P (H:derives G (sufficient P)):derives G (ready P).
Proof. unfold sufficient in H;destruct high;[exact H|exact (and_left _ _ _ H)]. Defined.
Definition entry_get P F u:=if lookups then GT (K P) F (idx P) u else Eq Zero Zero.
Definition reflection P u:=if lookups then Imp (lambda u) (lambda (image P)) else Eq Zero Zero.
Lemma entry_get_ren P F u f:rename_formula f (entry_get P F u)=entry_get (ren f P) (rename_term f F) (rename_term f u).
Proof. unfold entry_get;destruct lookups;[apply get_rename|reflexivity]. Qed.
Lemma entry_get_sub P F u f:subst_formula f (entry_get P F u)=entry_get (sub f P) (subst_term f F) (subst_term f u).
Proof. unfold entry_get;destruct lookups;[apply get_subst|reflexivity]. Qed.
Lemma reflection_ren P u f:rename_formula f (reflection P u)=reflection (ren f P) (rename_term f u).
Proof. unfold reflection;destruct lookups;[cbn [rename_formula];rewrite !lambda_rename|];reflexivity. Qed.
Lemma reflection_sub P u f:subst_formula f (reflection P u)=reflection (sub f P) (subst_term f u).
Proof. unfold reflection;destruct lookups;[cbn [subst_formula];rewrite !lambda_subst|];reflexivity. Qed.
Lemma entry_get_bounded P F u:bounded (entry_get P F u).
Proof. unfold entry_get;destruct lookups;[apply get_bounded|constructor]. Qed.
Lemma reflection_bounded P u:bounded (reflection P u).
Proof. unfold reflection;destruct lookups;[apply bounded_imp;apply lambda_bounded|constructor]. Qed.
Definition beginning P:=And (sufficient P) (And (ArithmeticOffsetEnvironmentSyntax.source_scoped (maps P) (depth P) (arity P) (env P))
 (And (Qscope (offsets P) (depth P) (image P)) (And (Qscope (offsets P) (depth P) (classifier P))
 (And (Jscope (observer P) (arity P) (decl P)) (And (normalenv (K P) (depth P) (env P))
 (And (entry_get P (env P) (image P)) (replaced (K P) rank (depth P) (env P) (decl P) (classifier P)))))))).
Definition observed P d F u V:=And (want (maps P) d (depth P) (arity P) (env P) F)
 (And (off (offsets P) Zero d (image P) u) (off (offsets P) Zero d (classifier P) V)).
Definition actual P d F u V:=let n:=Add (depth P) d in And (normalenv (K P) n F)
 (And (entry_get P F u) (And (replaced (K P) rank n F (decl P) V) (reflection P u))).
Definition point P d F u V:=Imp (observed P d F u V) (actual P d F u V).
Definition box P:=Add (lb (maps P)) (qb (offsets P)).
Definition row P d:=Imp (Le d (height P)) (alls 3 (box P) (point (lift 3 P) (up 3 d) (Var 2) (Var 1) (Var 0))).
Definition previous P d:=exists_block 3 (box P) (observed (lift 3 P) (up 3 d) (Var 2) (Var 1) (Var 0)).
Definition invariant P:=row (ren Datatypes.S P) (Var 0).
Local Ltac getH H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in getH R].

Lemma beginning_ren P g:rename_formula g (beginning P)=beginning (ren g P).
Proof. unfold beginning;cbn [rename_formula];rewrite sufficient_ren,ArithmeticOffsetEnvironmentSyntax.source_scoped_rename,!ArithmeticCheckerFacts.fact_rename,ArithmeticHereditaryNormalSyntax.environment_rename,entry_get_ren,replaced_rename;unfold rank;destruct high;reflexivity. Qed.
Lemma observed_ren P d F u V g:rename_formula g (observed P d F u V)=observed (ren g P) (rename_term g d) (rename_term g F) (rename_term g u) (rename_term g V).
Proof. unfold observed;cbn [rename_formula];rewrite ArithmeticOffsetEnvironmentBridge.output_rename,!ArithmeticOffsetSubstitutionSyntax.offset_rename;reflexivity. Qed.
Lemma observed_sub P d F u V g:subst_formula g (observed P d F u V)=observed (sub g P) (subst_term g d) (subst_term g F) (subst_term g u) (subst_term g V).
Proof. unfold observed;cbn [subst_formula];rewrite ArithmeticOffsetEnvironmentBridge.output_subst,!ArithmeticOffsetSubstitutionSyntax.offset_subst;reflexivity. Qed.
Lemma actual_ren P d F u V g:rename_formula g (actual P d F u V)=actual (ren g P) (rename_term g d) (rename_term g F) (rename_term g u) (rename_term g V).
Proof. unfold actual;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.environment_rename,entry_get_ren,replaced_rename,reflection_ren;unfold rank;destruct high;reflexivity. Qed.
Lemma actual_sub P d F u V g:subst_formula g (actual P d F u V)=actual (sub g P) (subst_term g d) (subst_term g F) (subst_term g u) (subst_term g V).
Proof. unfold actual;cbn [subst_formula];rewrite ArithmeticHereditaryNormalSyntax.environment_subst,entry_get_sub,replaced_subst,reflection_sub;unfold rank;destruct high;reflexivity. Qed.
Lemma point_ren P d F u V g:rename_formula g (point P d F u V)=point (ren g P) (rename_term g d) (rename_term g F) (rename_term g u) (rename_term g V).
Proof. unfold point;cbn [rename_formula];rewrite observed_ren,actual_ren;reflexivity. Qed.
Lemma point_sub P d F u V g:subst_formula g (point P d F u V)=point (sub g P) (subst_term g d) (subst_term g F) (subst_term g u) (subst_term g V).
Proof. unfold point;cbn [subst_formula];rewrite observed_sub,actual_sub;reflexivity. Qed.
Lemma row_ren P d g:rename_formula g (row P d)=row (ren g P) (rename_term g d).
Proof. unfold row;cbn [rename_formula];rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,lift_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub P d g:subst_formula g (row P d)=row (sub g P) (subst_term g d).
Proof. unfold row;cbn [subst_formula];rewrite ArithmeticUniversalBlocks.block_subst,point_sub,lift_sub,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma previous_ren P d g:rename_formula g (previous P d)=previous (ren g P) (rename_term g d).
Proof. unfold previous;rewrite ArithmeticBoundedClauseSyntax.block_rename,observed_ren,lift_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma bound_row P d:bounded (row P d).
Proof. apply bounded_imp;[constructor|apply alls_bounded,bounded_imp].
 - unfold observed;apply bounded_and;[apply ArithmeticOffsetEnvironmentBridge.output_bounded|apply bounded_and;apply ArithmeticCheckerFacts.fact_bounded].
 - unfold actual;apply bounded_and;[apply ArithmeticHereditaryNormalSyntax.environment_bounded|apply bounded_and;[apply entry_get_bounded|apply bounded_and;[apply replaced_bounded|apply reflection_bounded]]].
Qed.
Lemma invariant_inst P d:inst d (invariant P)=row P d.
Proof. unfold inst,invariant;rewrite row_sub,inst_frame;reflexivity. Qed.
Lemma invariant_next P:subst_formula next_subst (invariant P)=row (ren Datatypes.S P) (Succ (Var 0)).
Proof. unfold invariant;rewrite row_sub,next_frame;reflexivity. Qed.
Definition field_bounds G P d F u V (O:derives G (observed P d F u V)):
 forall j,j<3->derives G (Le ((fun a=>match a with 0=>V|1=>u|_=>F end) j) (box P)).
Proof. intros [|[|[|j]]] Hj;cbn;try lia.
 - eapply transitive with (t:=qb (offsets P));[eapply (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero d (classifier P) V 3);getH O|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive with (t:=qb (offsets P));[eapply (ArithmeticOffsetSubstitutionSyntax.field _ _ Zero d (image P) u 3);getH O|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive with (t:=lb (maps P));[eapply (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ d (env P) F 2);getH (and_left _ _ _ O)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition previous_intro G P d F u V (O:derives G (observed P d F u V)):derives G (previous P d).
Proof. unfold previous;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun a=>match a with 0=>V|1=>u|_=>F end));[exact (field_bounds _ _ _ _ _ _ O)|].
 rewrite observed_sub,assign_frame,ArithmeticLocalAssignments.assign_up;exact O. Defined.
Definition use_row G P d F u V (I:derives G (row P d)) (D:derives G (Le d (height P))) (O:derives G (observed P d F u V)):derives G (actual P d F u V).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 3 G (box P) _ _ (field_bounds _ _ _ _ _ _ O) (imp_elim _ _ _ I D)) as Z.
 rewrite point_sub,assign_frame,ArithmeticLocalAssignments.assign_up in Z;exact (imp_elim _ _ _ Z O). Defined.
Definition after_image G P d F u (B:derives G (beginning P)) (BD:derives G (Le d (height P)))
 (E:derives G (want (maps P) d (depth P) (arity P) (env P) F)) (U:derives G (off (offsets P) Zero d (image P) u)):derives G (previous P d).
Proof. pose proof (base_ready _ P (and_left _ _ _ B)) as R.
 pose proof (renaming _ _ Datatypes.S E) as PE;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PE.
 pose proof (renaming _ _ Datatypes.S U) as PU;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in PU.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ (offsets P) (depth P) Zero d (classifier P) ltac:(getH R) (transitive G d (height P) (ArithmeticOffsetSubstitutionSetup.source_bound (offsets P)) BD ltac:(getH R)) (zero _ _) ltac:(getH B))|].
 unfold shift_formula;rewrite previous_ren;eapply (previous_intro _ (ren Datatypes.S P) (shift_term d) (shift_term F) (shift_term u) (Var 0)).
 apply and_intro;[apply under;exact PE|apply and_intro;[apply under;exact PU|eapply and_right;apply here]].
Defined.
Definition after_map G P d F (B:derives G (beginning P)) (BD:derives G (Le d (height P)))
 (E:derives G (want (maps P) d (depth P) (arity P) (env P) F)):derives G (previous P d).
Proof. pose proof (base_ready _ P (and_left _ _ _ B)) as R.
 pose proof (renaming _ _ Datatypes.S E) as PE;rewrite ArithmeticOffsetEnvironmentBridge.output_rename in PE.
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite beginning_ren in PB. pose proof (renaming _ _ Datatypes.S BD) as PD.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ (offsets P) (depth P) Zero d (image P) ltac:(getH R) (transitive G d (height P) (ArithmeticOffsetSubstitutionSetup.source_bound (offsets P)) BD ltac:(getH R)) (zero _ _) ltac:(getH B))|].
 unfold shift_formula;rewrite previous_ren;eapply (after_image _ (ren Datatypes.S P) (shift_term d) (shift_term F) (Var 0));
 [apply under;exact PB|apply under;exact PD|apply under;exact PE|eapply and_right;apply here].
Defined.
Definition previous_at G P d (B:derives G (beginning P)) (BD:derives G (Le d (height P))):derives G (previous P d).
Proof. pose proof (base_ready _ P (and_left _ _ _ B)) as R. pose proof (and_left _ _ _ R) as F.
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite beginning_ren in PB. pose proof (renaming _ _ Datatypes.S BD) as PD.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G (maps P) d (depth P) (arity P) (env P) ltac:(getH F) (transitive G d (height P) (ArithmeticOffsetEnvironmentSetup.base_bound (maps P)) BD ltac:(getH R)) ltac:(getH B))|].
 unfold shift_formula;rewrite previous_ren;eapply (after_map _ (ren Datatypes.S P) (shift_term d) (Var 0));[apply under;exact PB|apply under;exact PD|eapply and_right;apply here].
Defined.
Definition base_point G P F u V (B:derives G (beginning P)) (O:derives G (observed P Zero F u V)):derives G (actual P Zero F u V).
Proof.
 pose proof (base_ready _ P (and_left _ _ _ B)) as R. pose proof (and_left _ _ _ R) as M.
 pose proof (ArithmeticOffsetEnvironmentZero.zero_identity _ (maps P) (env P) F ltac:(getH M) ltac:(getH (and_left _ _ _ O))) as EF.
 pose proof (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ (offsets P) ltac:(getH R)) as CQ.
 pose proof (ArithmeticOffsetShiftZero.zero_identity _ _ Zero (image P) u CQ ltac:(getH O)) as EU.
 pose proof (ArithmeticOffsetShiftZero.zero_identity _ _ Zero (classifier P) V CQ ltac:(getH O)) as EV.
 unfold actual;apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|getH B];split;[apply symmetry,arithmetic,addition_zero|split;[apply symmetry;exact EF|exact tt]].
 - apply and_intro.
   + unfold entry_get;unfold beginning,entry_get in B;destruct lookups;[|apply eq_reflexivity].
     eapply ArithmeticFactTransport.transport;[|getH B];split;[apply symmetry;exact EF|split;[apply eq_reflexivity|split;[apply symmetry;exact EU|exact tt]]].
   + apply and_intro.
     * eapply ArithmeticFactTransport.transport;[|getH B];split;[apply eq_reflexivity|split;[apply symmetry,arithmetic,addition_zero|split;[apply symmetry;exact EF|split;[apply eq_reflexivity|split;[apply symmetry;exact EV|exact tt]]]]].
     * unfold reflection;destruct lookups;[|apply eq_reflexivity].
       apply imp_intro;eapply ArithmeticTypedShiftLambda.shape_equal;[apply under;exact EU|apply here].
Defined.
Definition between G P d t u v (B:derives G (beginning P)) (U:derives G (off (offsets P) Zero d t u)) (V:derives G (off (offsets P) Zero (Succ d) t v)):
 derives G (raw (observer P) u v).
Proof. pose proof (base_ready _ P (and_left _ _ _ B)) as R. pose proof (and_left _ _ _ R) as M.
 assert (Q:derives G (ArithmeticOffsetSubstitutionSetup.conditions (offsets P))) by (getH R).
 assert (H:derives G (ArithmeticFusedRankOneReplaySyntax.room (observer P) (K P) (budget P))) by (getH M).
 assert (MJ:derives G (conditions (observer P))) by (getH H).
 eapply ArithmeticModelCarrier.original_fact;[getH R|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ Q)|exact (original_model _ _ MJ)|].
 exact (ArithmeticOffsetShiftCoherence.adjacent _ (ArithmeticOffsetSubstitutionSetup.coherence (offsets P)) Zero d t u v (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ Q) U V).
Defined.
Definition next_point G P d F u V H v Y (B:derives G (beginning P)) (BD:derives G (Le (Succ d) (height P)))
 (O:derives G (observed P d F u V)) (I:derives G (actual P d F u V)) (N:derives G (observed P (Succ d) H v Y)):
 derives G (actual P (Succ d) H v Y).
Proof.
 pose (L:=maps P). pose (W:=work P). pose (J:=observer P). pose (n:=Add (depth P) d).
 pose proof (base_ready _ P (and_left _ _ _ B)) as R. pose proof (and_left _ _ _ R) as M.
 assert (MC:derives G (ArithmeticWorkerConstructionSetup.conditions W)) by (getH M).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (getH M).
 assert (JR:derives G (ArithmeticFusedRankOneReplaySyntax.room J (K P) (budget P))) by (getH M).
 assert (MJ:derives G (conditions J)) by (getH JR).
 pose proof (ArithmeticWorkerConstructionSetup.source_conditions _ _ MC) as MK.
 assert (F0:derives G (ArithmeticOffsetEnvironmentSyntax.mapped L d (env P) F)) by (getH (and_left _ _ _ O)).
 assert (F1:derives G (ArithmeticOffsetEnvironmentSyntax.mapped L (Succ d) (env P) H)) by (getH (and_left _ _ _ N)).
 assert (DEP:derives G (Eq (Add (depth P) (Succ d)) (Succ n))) by (apply arithmetic,addition_successor).
 assert (SX:derives G (scoped (K P) (Add (depth P) (Succ d)) (arity P) H)).
 { eapply (ArithmeticHereditaryCarrier.two_model_fact G (ArithmeticOffsetEnvironmentSetup.target_bound L) (worker_bound (K P)) (ArithmeticOffsetEnvironmentSetup.completion_bound L) (syntax_bound (K P))
 (ArithmeticOffsetEnvironmentSetup.completion_table L) (syntax_table (K P)) (ArithmeticOffsetEnvironmentSetup.target_table L) (worker_table (K P)) ArithmeticHereditaryProgram.EnvScope [Add (depth P) (Succ d);arity P;H]);
 [getH M|getH M|exact (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ (ArithmeticOffsetEnvironmentSetup.coherence _ _ ML))|exact (original_model _ _ MK)|exact (ArithmeticOffsetEnvironmentSetup.target_model _ _ ML)|exact (worker_model _ _ MK)|getH (and_left _ _ _ N)]. }
 assert (S:derives G (scoped (K P) (Succ n) (arity P) H)) by (eapply ArithmeticFactTransport.transport;[|exact SX];split;[exact DEP|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]).
 assert (BH:derives G (Le H (budget P))) by (eapply transitive with (t:=lb L);[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ _ _ _ 2 F1)|getH R]).
 assert (BN:derives G (Le (Succ n) (budget P))) by (eapply left_equality;[exact DEP|eapply transitive with (t:=Add (depth P) (height P));[apply ArithmeticAdditionOrder.right_monotone;exact BD|getH R]]).
 pose proof (between _ P d (image P) u v B ltac:(getH O) ltac:(getH N)) as SU.
 pose proof (between _ P d (classifier P) V Y B ltac:(getH O) ltac:(getH N)) as SV.
 assert (NX:derives G (And (normalenv (K P) (Succ n) H) (replaced (K P) rank (Succ n) H (decl P) Y))).
 { unfold rank;unfold actual,rank in I;unfold beginning,sufficient,rank in B;destruct high.
   - exact (ArithmeticFusedFutureEnvironmentStep.restore G W L J (budget P) d n (arity P) (env P) F H (decl P) V Y M F0 F1 ltac:(getH I) ltac:(getH I) S SV ltac:(getH B) BN ltac:(getH R) BH ltac:(getH R)).
   - exact (ArithmeticFusedFutureEnvironmentStep.restore_zero G W L J (budget P) d n (arity P) (env P) F H (decl P) V Y M (and_right _ _ _ (and_left _ _ _ B)) F0 F1 ltac:(getH I) ltac:(getH I) S SV ltac:(getH B) BN ltac:(getH R) BH ltac:(getH R)). }
 assert (SH:derives G (ArithmeticHereditaryFacts.fact (worker_table (K P)) (Succ (worker_bound (K P))) ArithmeticHereditaryProgram.EnvShift [F;H])) by
 exact (ArithmeticFusedFutureEnvironmentStep.step_shift _ W L J (budget P) d (env P) F H M F0 F1).
 assert (GT':derives G (entry_get P H v)).
 { unfold entry_get;unfold actual,entry_get in I;destruct lookups;[|apply eq_reflexivity].
   exact (ArithmeticFusedFutureLookupStep.restore _ W J (budget P) F H (idx P) u v MC MJ ltac:(getH M) ltac:(getH R) BH ltac:(getH R) ltac:(getH I) SH SU). }
 unfold actual;apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ NX)];split;[apply symmetry;exact DEP|split;[apply eq_reflexivity|exact tt]].
 - apply and_intro;[exact GT'|apply and_intro].
   + eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ NX)];split;[apply eq_reflexivity|split;[apply symmetry;exact DEP|do 3 (split;[apply eq_reflexivity|]);exact tt]].
   + unfold reflection;unfold actual,reflection in I;destruct lookups;[|apply eq_reflexivity].
     apply imp_intro;eapply imp_elim;[apply under;getH I|eapply ArithmeticTypedShiftLambda.reflect;[apply under;exact (original_model _ _ MJ)|apply under;exact SU|apply here]].
Defined.
Definition following G P d H v Y (B:derives G (beginning P)) (BD:derives G (Le (Succ d) (height P)))
 (I:derives G (row P d)) (N:derives G (observed P (Succ d) H v Y)):derives G (actual P (Succ d) H v Y).
Proof. pose (W:=box P).
 pose proof (push 3 W G _ B) as PB;unfold raise in PB;rewrite beginning_ren in PB.
 pose proof (push 3 W G _ I) as PI;unfold raise in PI;rewrite row_ren in PI.
 pose proof (push 3 W G _ N) as PN;unfold raise in PN;rewrite observed_ren in PN.
 pose proof (push 3 W G _ BD) as PD.
 eapply (eliminate 3 W);[|exact (previous_at G P d B (ArithmeticCallBounds.forget_successor _ _ _ BD))];unfold raise;rewrite actual_ren.
 eapply (next_point _ (lift 3 P) (up 3 d) (Var 2) (Var 1) (Var 0) (up 3 H) (up 3 v) (up 3 Y));[apply under;exact PB|apply under;exact PD|apply here| |apply under;exact PN].
 eapply use_row;[apply under;exact PI|apply ArithmeticCallBounds.forget_successor;apply under;exact PD|apply here].
Defined.
Definition base G P (B:derives G (beginning P)):derives G (row P Zero).
Proof. pose (C:=Le Zero (height P)::G). pose proof (push 3 (box P) C _ (under _ _ _ B)) as PB;unfold raise in PB;rewrite beginning_ren in PB.
 apply imp_intro,introduce,imp_intro;eapply base_point;[apply under;exact PB|apply here]. Defined.
Definition advance G P d (B:derives G (beginning P)) (I:derives G (row P d)):derives G (row P (Succ d)).
Proof. pose (C:=Le (Succ d) (height P)::G). pose (W:=box P).
 pose proof (push 3 W C _ (under _ _ _ B)) as PB;unfold raise in PB;rewrite beginning_ren in PB.
 pose proof (push 3 W C _ (under _ _ _ I)) as PI;unfold raise in PI;rewrite row_ren in PI.
 pose proof (push 3 W C _ (here G (Le (Succ d) (height P)))) as PD.
 apply imp_intro,introduce,imp_intro;eapply (following _ (lift 3 P) (up 3 d) (Var 2) (Var 1) (Var 0));
 [apply under;exact PB|apply under;exact PD|apply under;exact PI|apply here].
Defined.
Definition all_depths G P (B:derives G (beginning P)):derives G (All (invariant P)).
Proof. apply induct;[apply bound_row|rewrite invariant_inst;exact (base _ _ B)|].
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite beginning_ren in PB.
 apply all_intro,imp_intro;rewrite invariant_next;eapply advance;[apply under;exact PB|apply here].
Defined.
Definition at_depth G P d F u V (B:derives G (beginning P)) (BD:derives G (Le d (height P))) (O:derives G (observed P d F u V)):
 derives G (actual P d F u V).
Proof. pose proof (all_elim G _ d (all_depths _ _ B)) as Q;rewrite invariant_inst in Q;eapply use_row;[exact Q|exact BD|exact O].
Defined.
End ByMode.
End Core.

(** Existing ranked entry interface keeps lookup/reflection enabled. *)
Module Ranked.
Definition rank:=Core.rank.
Definition sufficient:=Core.sufficient.
Definition sufficient_ren:=Core.sufficient_ren.
Definition base_ready:=Core.base_ready.
Definition beginning:=Core.beginning true.
Definition observed:=Core.observed.
Definition actual:=Core.actual true.
Definition point:=Core.point true.
Definition box:=Core.box.
Definition row:=Core.row true.
Definition previous:=Core.previous.
Definition invariant:=Core.invariant true.
Definition beginning_ren:=Core.beginning_ren true.
Definition observed_ren:=Core.observed_ren.
Definition observed_sub:=Core.observed_sub.
Definition actual_ren:=Core.actual_ren true.
Definition actual_sub:=Core.actual_sub true.
Definition point_ren:=Core.point_ren true.
Definition point_sub:=Core.point_sub true.
Definition row_ren:=Core.row_ren true.
Definition row_sub:=Core.row_sub true.
Definition previous_ren:=Core.previous_ren.
Definition bound_row:=Core.bound_row true.
Definition invariant_inst:=Core.invariant_inst true.
Definition invariant_next:=Core.invariant_next true.
Definition field_bounds:=Core.field_bounds.
Definition previous_intro:=Core.previous_intro.
Definition use_row:=Core.use_row true.
Definition after_image:=Core.after_image true.
Definition after_map:=Core.after_map true.
Definition previous_at:=Core.previous_at true.
Definition base_point:=Core.base_point true.
Definition between:=Core.between true.
Definition next_point:=Core.next_point true.
Definition following:=Core.following true.
Definition base:=Core.base true.
Definition advance:=Core.advance true.
Definition all_depths:=Core.all_depths true.
Definition at_depth:=Core.at_depth true.
End Ranked.

(** Preserve the rank-one interface; rank zero uses Ranked with false. *)
Definition beginning:=Ranked.beginning true.
Definition observed:=Ranked.observed.
Definition actual:=Ranked.actual true.
Definition point:=Ranked.point true.
Definition box:=Ranked.box.
Definition row:=Ranked.row true.
Definition previous:=Ranked.previous.
Definition invariant:=Ranked.invariant true.
Definition beginning_ren:=Ranked.beginning_ren true.
Definition observed_ren:=Ranked.observed_ren.
Definition observed_sub:=Ranked.observed_sub.
Definition actual_ren:=Ranked.actual_ren true.
Definition actual_sub:=Ranked.actual_sub true.
Definition point_ren:=Ranked.point_ren true.
Definition point_sub:=Ranked.point_sub true.
Definition row_ren:=Ranked.row_ren true.
Definition row_sub:=Ranked.row_sub true.
Definition previous_ren:=Ranked.previous_ren.
Definition bound_row:=Ranked.bound_row true.
Definition invariant_inst:=Ranked.invariant_inst true.
Definition invariant_next:=Ranked.invariant_next true.
Definition field_bounds:=Ranked.field_bounds.
Definition previous_intro:=Ranked.previous_intro.
Definition use_row:=Ranked.use_row true.
Definition after_image:=Ranked.after_image true.
Definition after_map:=Ranked.after_map true.
Definition previous_at:=Ranked.previous_at true.
Definition base_point:=Ranked.base_point true.
Definition between:=Ranked.between true.
Definition next_point:=Ranked.next_point true.
Definition following:=Ranked.following true.
Definition base:=Ranked.base true.
Definition advance:=Ranked.advance true.
Definition all_depths:=Ranked.all_depths true.
Definition at_depth:=Ranked.at_depth true.
End ArithmeticFusedFutureOffsetEntries.
Print Assumptions ArithmeticFusedFutureOffsetEntries.previous_at.
Print Assumptions ArithmeticFusedFutureOffsetEntries.all_depths.
Print Assumptions ArithmeticFusedFutureOffsetEntries.at_depth.
Print Assumptions ArithmeticFusedFutureOffsetEntries.Ranked.at_depth.
Print Assumptions ArithmeticFusedFutureOffsetEntries.Core.at_depth.
