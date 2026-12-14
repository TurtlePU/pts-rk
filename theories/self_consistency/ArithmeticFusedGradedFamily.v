(** Source-row family with graded validity on the joined outputs. The root
    context carries the same lookup certificate and grade envelope as the
    destinations of retained path edges. The sixteen physical coordinates
    are exactly those of the ordinary frame family. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerFacts
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions
 ArithmeticFusedGradedLookup ArithmeticFusedResidualResult ArithmeticTypedFamilyInvariant.

Module ArithmeticFusedGradedFamily.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module F := ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Local Abbreviation rn := rename_term.
Local Abbreviation sb := subst_term.

Record family := Family { frame : F.family; seed : term; grade : term }.
Definition origin P := F.origin (frame P).
Definition action f P := Family (F.action f (frame P)) (f (seed P)) (f (grade P)).
Definition ren f := action (rn f).
Definition sub f := action (sb f).
Definition lift n := ren (fun i=>n+i).
Lemma action_ext P f h (same:forall t,f t=h t) : action f P=action h P.
Proof. unfold action;f_equal;[apply F.action_ext,same|apply same|apply same]. Qed.
Lemma action_comp P f h : action f (action h P)=action (fun t=>f (h t)) P.
Proof. unfold action;cbn [frame seed grade];rewrite F.action_comp;reflexivity. Qed.
Lemma action_id P : action (fun t=>t) P=P.
Proof. destruct P;unfold action;cbn [frame seed grade];rewrite F.action_id;reflexivity. Qed.
Lemma lift_ren n P f : ren (ArithmeticClauseRenaming.lift_many n f) (lift n P)=lift n (ren f P).
Proof. unfold lift,ren;rewrite !action_comp;apply action_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma lift_sub n P f : sub (ArithmeticGroundHornSyntax.lifts n f) (lift n P)=lift n (sub f P).
Proof. unfold lift,ren,sub;rewrite !action_comp;apply action_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma assign_family n P a : sub (ArithmeticLocalAssignments.assign n a) (lift n P)=P.
Proof. unfold lift,sub,ren;rewrite action_comp;rewrite <-(action_id P) at 2;
 apply action_ext;intro t;apply ArithmeticLocalAssignments.assign_up. Qed.

Definition state P a k C := And (F.state (frame P) a k C)
 (ArithmeticFusedGradedLookup.state (ArithmeticFusedFutureWorldEnvironment.prefixes (F.fixed (frame P)))
   (seed P) (grade P) (a 12) (a 13)).
Definition result P a k C t A := ArithmeticFusedResidualResult.result
 (F.local (frame P) a k C) (F.worlds (frame P))
 (ArithmeticFusedFutureWorldEnvironment.width (F.fixed (frame P))) (seed P) (grade P) t A.
Definition response P a k C t A := Imp (state P a k C)
 (Imp (F.normal (frame P) k t) (result P a k C t A)).
Definition spec P k C t A := alls 16 (F.box (frame P))
 (response (lift 16 P) Var (up 16 k) (up 16 C) (up 16 t) (up 16 A)).

Lemma state_ren P a k C f : rename_formula f (state P a k C)=
 state (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C).
Proof. unfold state;cbn [rename_formula];rewrite ArithmeticFusedFutureFamilyActions.state_ren,
 ArithmeticFusedGradedLookup.state_ren;reflexivity. Qed.
Lemma state_sub P a k C f : subst_formula f (state P a k C)=
 state (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C).
Proof. unfold state;cbn [subst_formula];rewrite ArithmeticFusedFutureFamilyActions.state_sub,
 ArithmeticFusedGradedLookup.state_sub;reflexivity. Qed.
Lemma response_ren P a k C t A f : rename_formula f (response P a k C t A)=
 response (ren f P) (fun i=>rn f (a i)) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold response,result;cbn [rename_formula];rewrite state_ren,ArithmeticFusedFutureFamilyActions.normal_ren,
 ArithmeticFusedResidualResult.result_ren,ArithmeticFusedFutureFamilyActions.local_ren,
 ArithmeticFusedFutureFamilyActions.worlds_ren;reflexivity. Qed.
Lemma response_sub P a k C t A f : subst_formula f (response P a k C t A)=
 response (sub f P) (fun i=>sb f (a i)) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold response,result;cbn [subst_formula];rewrite state_sub,ArithmeticFusedFutureFamilyActions.normal_sub,
 ArithmeticFusedResidualResult.result_sub,ArithmeticFusedFutureFamilyActions.local_sub,
 ArithmeticFusedFutureFamilyActions.worlds_sub;reflexivity. Qed.
Lemma spec_ren P k C t A f : rename_formula f (spec P k C t A)=
 spec (ren f P) (rn f k) (rn f C) (rn f t) (rn f A).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,response_ren,lift_ren,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma spec_sub P k C t A f : subst_formula f (spec P k C t A)=
 spec (sub f P) (sb f k) (sb f C) (sb f t) (sb f A).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,response_sub,lift_sub,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma spec_bounded P k C t A : bounded (spec P k C t A).
Proof. apply alls_bounded,bounded_imp;[apply bounded_and;[apply F.state_bounded|apply ArithmeticFusedGradedLookup.state_bounded]
 |apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticFusedResidualResult.result_bounded]]. Qed.

Definition schema : ArithmeticTypedFamilyInvariant.signature.
Proof.
 refine {|ArithmeticTypedFamilyInvariant.schema_family:=family;
   ArithmeticTypedFamilyInvariant.schema_action:=action;
   ArithmeticTypedFamilyInvariant.schema_ext:=action_ext;
   ArithmeticTypedFamilyInvariant.schema_comp:=action_comp;
   ArithmeticTypedFamilyInvariant.schema_id:=action_id;
   ArithmeticTypedFamilyInvariant.schema_origin:=origin;
   ArithmeticTypedFamilyInvariant.schema_origin_action:=_;
   ArithmeticTypedFamilyInvariant.schema_spec:=spec;
   ArithmeticTypedFamilyInvariant.schema_bounded:=spec_bounded;
   ArithmeticTypedFamilyInvariant.schema_ren:=spec_ren;
   ArithmeticTypedFamilyInvariant.schema_sub:=spec_sub|}.
 intros;reflexivity.
Defined.

Definition introduce G P k C t A
 (step:forall J f,(forall X,derives G X->derives J (rename_formula f X))->forall a,
   (forall i,i<16->derives J (Le (a i) (F.box (frame (ren f P)))))->
   derives J (state (ren f P) a (rn f k) (rn f C))->
   derives J (F.normal (frame (ren f P)) (rn f k) (rn f t))->
   derives J (result (ren f P) a (rn f k) (rn f C) (rn f t) (rn f A))):
 derives G (spec P k C t A).
Proof.
 unfold spec,response;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (step _ (fun i=>16+i)).
 - intros X h;apply under,under;exact (push 16 (F.box (frame P)) G _ h).
 - intros i hi;apply under,under;exact (ArithmeticClauseAssignments.variable_bound 16 (F.box (frame P)) G i hi).
 - apply under,here.
 - apply here.
Defined.
Definition use G P a k C t A (bound:forall i,i<16->derives G (Le (a i) (F.box (frame P))))
 (h:derives G (spec P k C t A)) (s:derives G (state P a k C)) (n:derives G (F.normal (frame P) k t)):
 derives G (result P a k C t A).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 16 G (F.box (frame P)) _ a bound h) as selected.
 rewrite response_sub,assign_family,!ArithmeticLocalAssignments.assign_up in selected.
 exact (imp_elim _ _ _ (imp_elim _ _ _ selected s) n).
Defined.
End ArithmeticFusedGradedFamily.
Print Assumptions ArithmeticFusedGradedFamily.schema.
Print Assumptions ArithmeticFusedGradedFamily.introduce.
Print Assumptions ArithmeticFusedGradedFamily.use.
