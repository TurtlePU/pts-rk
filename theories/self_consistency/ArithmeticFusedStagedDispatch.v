(** Literal normalized rule dispatch on the shorter source pool.  The
    product, lambda and application callbacks see the same least table
    as the strict child call.  All other clauses are discharged here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticHornProofs ArithmeticCheckerProgram ArithmeticNormalizedProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingLeafSteps
 ArithmeticFiniteLeastRelation ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax ArithmeticHornClosureLaws
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax
 ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure ArithmeticFusedTypingClosure ArithmeticTypingRowDescent
 ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyInduction
 ArithmeticFusedSourceRange ArithmeticFusedStagedSource.
Module ArithmeticFusedStagedDispatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax.
Module F:=ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Module I:=ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Module C:=ArithmeticTypedFamilyClosure.ArithmeticTypedFamilyClosure.
Module D:=ArithmeticFusedFutureFamilyInduction.ArithmeticFusedFutureFamilyInduction.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedStagedSource.ArithmeticFusedStagedSource.
Local Abbreviation window:=ArithmeticFusedSourceRange.window.
Local Abbreviation reserve:=ArithmeticFusedSourceRange.reserve.
Local Abbreviation rn:=rename_term.
Local Abbreviation O P:=(F.origin P).
Local Abbreviation N P:=(R.carrier (O P)).
Local Abbreviation move G J f:=(forall X,derives G X->derives J (rename_formula f X)).

(** External readiness contains the physical model and its fixed numerical
    bounds. A leaf method must derive the result from original typing.
    These methods are instantiated separately for each bounded family. *)
Record methods (obs:S0.observation) := Methods {
 ready_in : list formula -> F.family -> S0.payload obs -> Type;
 source_ready : forall G P data, ready_in G P data -> D.ready G P;
 move_ready : forall G J f P data, move G J f -> ready_in G P data ->
   ready_in J (F.ren f P) (S0.move obs (rn f) data);
 at_window : forall G P data e, ready_in G P data -> ready_in G (window P e) data;
 leaf_spec : forall G P data g k C0 kind code A, ready_in G P data ->
   derives G (ArithmeticTypedEnvironmentSyntax.typing (O P) k C0 (unary (ArithmeticTypingLeafSteps.tag kind) code) A) ->
   derives G (I.schema_spec (S0.result_schema obs) (S0.at_grade obs P data g)
    k C0 (unary (ArithmeticTypingLeafSteps.tag kind) code) A)
}.

(** A remembered source already supplies its original normalized model.
    Legacy physical instances obtain the same model from their frame. *)
Record source_methods (obs:S0.observation) := SourceMethods {
 source_state : list formula -> F.family -> S0.payload obs -> Type;
 source_model : forall G P data, source_state G P data -> derives G (conditions (O P));
 move_state : forall G J f P data, move G J f -> source_state G P data ->
   source_state J (F.ren f P) (S0.move obs (rn f) data);
 window_state : forall G P data e, source_state G P data -> source_state G (window P e) data;
 source_leaf : forall G P data g k C0 kind code A, source_state G P data ->
   derives G (ArithmeticTypedEnvironmentSyntax.typing (O P) k C0 (unary (ArithmeticTypingLeafSteps.tag kind) code) A) ->
   derives G (I.schema_spec (S0.result_schema obs) (S0.at_grade obs P data g)
    k C0 (unary (ArithmeticTypingLeafSteps.tag kind) code) A)
}.
Definition physical_methods {obs} (m:methods obs):source_methods obs :=
 SourceMethods obs (ready_in obs m) (fun G P data h=>D.model G P (source_ready obs m G P data h))
 (move_ready obs m) (at_window obs m) (leaf_spec obs m).
Module Source.
Section Dispatch.
Variable obs:S0.observation.
Variable method:source_methods obs.
Local Abbreviation schema := (S0.result_schema obs).
Local Abbreviation family := (S0.at_grade obs).
Local Abbreviation env P seed e g := (family (window P e) seed g).
Local Abbreviation rdata f := (S0.move obs (rn f)).
Local Abbreviation prepared := (source_state obs method).

Lemma raised_data n data f:rdata (lift_many n f) (rdata (fun i=>n+i) data)=
 rdata (fun i=>n+i) (rdata f data).
Proof. rewrite !S0.move_comp;apply S0.move_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma data_comp data f h:rdata h (rdata f data)=rdata (fun i=>h (f i)) data.
Proof. rewrite S0.move_comp;apply S0.move_ext;intro t;apply rename_term_comp. Qed.
Lemma data_id data:rdata (fun i=>i) data=data.
Proof. rewrite <-(S0.move_id obs data) at 2;apply S0.move_ext;apply ArithmeticClauseRenaming.term_identity. Qed.
Definition asked P seed e g x:=I.at_code schema (env P seed e g) x.
Lemma asked_ren P seed e g x f:rename_formula f (asked P seed e g x)=
 asked (F.ren f P) (rdata f seed) (rn f e) (rn f g) (rn f x).
Proof. unfold asked;rewrite I.at_code_rename;unfold I.rename_family;rewrite S0.action_at;reflexivity. Qed.
Lemma demand_ren P seed M b j x e g f:rename_formula f (S0.demand obs P seed M b j x e g)=
 S0.demand obs (F.ren f P) (rdata f seed) (rn f M) (rn f b) (rn f j) (rn f x) (rn f e) (rn f g).
Proof. unfold S0.demand;cbn [rename_formula];rewrite I.at_code_rename;unfold I.rename_family;rewrite S0.action_at;reflexivity. Qed.
Lemma support_ren P seed M b j x f:rename_formula f (S0.support obs P seed M b j x)=
 S0.support obs (F.ren f P) (rdata f seed) (rn f M) (rn f b) (rn f j) (rn f x).
Proof. unfold S0.support;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,demand_ren,F.lift_ren,raised_data,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_ren lit P seed M b j x f:rename_formula f (S0.row obs lit P seed M b j x)=
 S0.row obs lit (F.ren f P) (rdata f seed) (rn f M) (rn f b) (rn f j) (rn f x).
Proof. destruct lit;unfold S0.row;cbn [rename_formula];rewrite R.result_ren,support_ren;reflexivity. Qed.
Lemma rows_ren lit P seed M b j f:rename_formula f (S0.rows obs lit P seed M b j)=
 S0.rows obs lit (F.ren f P) (rdata f seed) (rn f M) (rn f b) (rn f j).
Proof. unfold S0.rows;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,row_ren,F.lift_ren,raised_data,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.

Definition leaf_branch G P seed g L x c kind k C0 code A
 (shape:ArithmeticHornProofs.head (body c)=query Typing [k;C0;unary (ArithmeticTypingLeafSteps.tag kind) code;A])
 (ready:prepared G P seed) (original:derives G (C.actual schema (family P seed g) x)):
 branch c G (normal_bound (O P)) (syntax_table (O P)) (Succ (syntax_bound (O P))) L (N P) x
  (inst x (I.property schema (family P seed g))).
Proof.
 pose proof (C.head schema G (family P seed g) L x c original) as typed;rewrite shape in typed.
 unfold C.actual,I.up_family,I.rename_family in typed;rewrite S0.action_at,!S0.origin_at in typed.
 unfold branch,raise;rewrite renamed_instance,I.property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite I.property_inst,shape.
 unfold I.rename_family;rewrite S0.action_at.
 apply I.introduce;eapply (source_leaf obs method);[|exact typed].
 eapply (move_state obs method);[|exact ready].
 intros A0 ha;apply under, push;exact ha.
Defined.
Definition simple G P seed g L x (ready:prepared G P seed)
 (original:derives G (C.actual schema (family P seed g) x)):
 branches ArithmeticFusedTypingClosure.simple G (normal_bound (O P)) (syntax_table (O P))
  (Succ (syntax_bound (O P))) L (N P) x (inst x (I.property schema (family P seed g))).
Proof.
 unfold ArithmeticFusedTypingClosure.simple,ArithmeticFusedTypingClosure.prefix,ArithmeticFusedTypingClosure.suffix,
   program,all_operations,selected;cbn [map concat List.app firstn skipn].
 repeat (split;[first [rewrite <-(S0.origin_at obs P seed g);eapply (C.other_branch schema G (family P seed g) L x);[reflexivity|discriminate]|
   exact (leaf_branch G P seed g L x typing_sort false (Var 0) (Var 1) (Var 2) (unary TSort (nc 0)) eq_refl ready original)|
   exact (leaf_branch G P seed g L x typing_variable true (Var 0) (Var 1) (Var 2) (Var 4) eq_refl ready original)]|]);exact tt.
Defined.

Definition actual G P seed g j T L x (ready:prepared G P seed) (fit:derives G (Le x (normal_bound (O P))))
 (pool:derives G (R.state (O P) j T L)) (literal:derives G (R.instance_at (O P) L x)):
 derives G (C.actual schema (family P seed g) x).
Proof.
 unfold C.actual;rewrite S0.origin_at.
 pose proof (source_model obs method _ _ _ ready) as m.
 assert (hx:derives G (Le (Succ x) (N P))) by (apply ArithmeticSuccessorDeductions.successor_monotone;exact fit).
 apply and_intro;[exact hx|].
 eapply imp_elim;[exact (ArithmeticPositiveClosureSyntax.use_closed _ (R.operator (O P)) (normal_table (O P)) (N P) x
   (ArithmeticFiniteLeastRelation.least_closed _ _ _ _ (normal_model _ _ m)) hx)|].
 eapply ArithmeticPositiveMonotonicity.monotone;[exact (R.original_rows _ _ _ _ _ m pool)|].
 rewrite <-ArithmeticHornClosureLaws.instance_formula;exact literal.
Defined.

(** Obligations receive the shorter table verbatim. The finite list of
    branches reduces to precisely the product, lambda and application rules. *)
Definition structural G P seed M b := forall j T L x e g,
 prepared G P seed -> derives G (Le (Succ j) (N P)) -> derives G (S0.rows obs false P seed M b j) ->
 derives G (Le T (R.pool_limit (O P))) -> derives G (Le L (R.pool_limit (O P))) ->
 derives G (R.state (O P) j T L) -> derives G (Le x (normal_bound (O P))) ->
 derives G (R.instance_at (O P) L x) -> derives G (Le (reserve e M (Succ j)) b) ->
 derives G (Le (Add g (Succ j)) (N P)) -> derives G (C.actual schema (env P seed e g) x) ->
 branches ArithmeticFusedTypingClosure.critical G (normal_bound (O P)) (syntax_table (O P))
   (Succ (syntax_bound (O P))) L (N P) x (inst x (I.property schema (env P seed e g))).
Definition critical G P seed M b := forall J f,move G J f->structural J (F.ren f P) (rdata f seed) (rn f M) (rn f b).
Lemma frame_comp P f h:F.ren h (F.ren f P)=F.ren (fun i=>h (f i)) P.
Proof. unfold F.ren;rewrite F.action_comp;apply F.action_ext;intro t;apply rename_term_comp. Qed.
Definition carry_critical G P seed M b (cases:critical G P seed M b) J f (mv:move G J f):
 critical J (F.ren f P) (rdata f seed) (rn f M) (rn f b).
Proof.
 intros K h mv';rewrite frame_comp,data_comp,!rename_term_comp;apply cases.
 intros X d;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply mv',mv;exact d.
Defined.
Record stage G P seed M b j:=Stage {
 ready:prepared G P seed; cases:critical G P seed M b; height:derives G (Le (Succ j) (N P));
 previous:derives G (S0.rows obs false P seed M b j) }.
Arguments ready {G P seed M b j} _.
Arguments cases {G P seed M b j} _.
Arguments height {G P seed M b j} _.
Arguments previous {G P seed M b j} _.
Definition carry G P seed M b j (d:stage G P seed M b j) J f (mv:move G J f):
 stage J (F.ren f P) (rdata f seed) (rn f M) (rn f b) (rn f j).
Proof.
 constructor;[exact (move_state obs method G J f P seed mv (ready d))|exact (carry_critical _ _ _ _ _ (cases d) J f mv)|
  exact (mv _ (height d))|]. pose proof (mv _ (previous d)) as h;rewrite rows_ren in h;exact h.
Defined.
Definition here_critical G P seed M b (c:critical G P seed M b):structural G P seed M b.
Proof.
 pose (id:=fun j:nat=>j).
 assert (mv:move G G id) by (intros X h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
 pose proof (c G id mv) as h;unfold id in h;rewrite !ArithmeticClauseRenaming.term_identity in h.
 assert (e:F.ren (fun j=>j) P=P) by
   (unfold F.ren;rewrite <-(F.action_id P) at 2;apply F.action_ext;intro t;apply ArithmeticClauseRenaming.term_identity).
 rewrite e,data_id in h;exact h.
Defined.

Definition literal G P seed M b j x e g (d:stage G P seed M b j)
 (fit:derives G (Le x (normal_bound (O P)))) (present:derives G (R.result true (O P) j x))
 (span:derives G (Le (reserve e M (Succ j)) b)) (grade:derives G (Le (Add g (Succ j)) (N P))):
 derives G (asked P seed e g x).
Proof.
 eapply R.use_point;[exact present|].
 intros J f mv T L bt bl st. rewrite asked_ren.
 pose (P':=F.ren f P). pose (E:=env P' (rdata f seed) (rn f e) (rn f g)).
 pose proof (carry G P seed M b j d J f mv) as cur.
 pose proof (window_state obs method _ _ _ (rn f e) (ready cur)) as wr.
 pose proof (actual J (window P' (rn f e)) (rdata f seed) (rn f g) (rn f j) T L (rn f x) wr
   (mv _ fit) (and_left _ _ _ st) (and_right _ _ _ st)) as old.
 change (derives J (I.at_code schema E (rn f x)));rewrite <-I.property_inst.
 pose proof (simple J (window P' (rn f e)) (rdata f seed) (rn f g) L (rn f x) wr old) as trivial.
 pose proof (here_critical _ _ _ _ _ (cases cur) (rn f j) T L (rn f x) (rn f e) (rn f g) (ready cur)
   (height cur) (previous cur) bt bl (and_left _ _ _ st) (mv _ fit) (and_right _ _ _ st) (mv _ span) (mv _ grade) old) as main.
 eapply or_elim;[exact (ArithmeticFusedTypingClosure.divide J _ _ _ L _ (rn f x) (and_right _ _ _ st))| |].
 - eapply ArithmeticRelativeHornCases.run;[eapply branches_weaken;[|exact trivial];intros X hx;right;exact hx|apply here].
 - eapply ArithmeticRelativeHornCases.run;[eapply branches_weaken;[|exact main];intros X hx;right;exact hx|apply here].
Defined.

Definition support G P seed M b j x (d:stage G P seed M b j)
 (fit:derives G (Le x (normal_bound (O P)))) (present:derives G (R.result true (O P) j x)):
 derives G (S0.support obs P seed M b (Succ j) x).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose (f:=fun i:nat=>2+i).
 match goal with |-derives ?J _=>assert (mv:move G J f) by
   (intros X h;apply under,under;exact (push 2 _ G X h)) end.
 pose proof (mv _ present) as row;rewrite R.result_ren in row.
 exact (literal _ (F.ren f P) (rdata f seed) (rn f M) (rn f b) (rn f j) (rn f x) (Var 1) (Var 0)
   (carry _ _ _ _ _ _ d _ f mv) (mv _ fit) row (under _ _ _ (here _ _)) (here _ _)).
Defined.

Definition dispatch G P seed M b (initial:prepared G P seed) (rules:critical G P seed M b):
 S0.case_deductions obs G P seed M b.
Proof.
 intros J f mv j hj ih. pose (p:=F.ren f P).
 pose (d:=Stage J p (rdata f seed) (rn f M) (rn f b) j (move_state obs method G J f P seed mv initial)
   (carry_critical G P seed M b rules J f mv) hj ih).
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose (up1:=fun i:nat=>1+i).
 match goal with |-derives ?K _=>assert (lift:move J K up1) by
   (intros X h;apply under;exact (push 1 _ J X h)) end.
 eapply (support _ (F.ren up1 p) (rdata up1 (rdata f seed)) (rn up1 (rn f M)) (rn up1 (rn f b))
   (rn up1 j) (Var 0));[exact (carry _ _ _ _ _ _ d _ up1 lift)|
   apply under;exact (ArithmeticClauseAssignments.variable_bound 1 (normal_bound (O p)) J 0 ltac:(auto))|apply here].
Defined.
Definition original_typing G P seed M b e k C0 t A (initial:prepared G P seed)
 (rules:critical G P seed M b) (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (O P) k C0 t A))
 (span:derives G (Le (reserve e M (N P)) b)):
 derives G ((I.schema_spec schema) (env P seed e Zero) k C0 t A).
Proof.
 exact (S0.original_typing obs _ _ _ _ _ _ _ _ _ _ (source_model obs method _ _ _ initial) ty
   (dispatch _ _ _ _ _ initial rules) span).
Defined.
End Dispatch.
End Source.

(* Keep the physical interface, including its original method type. *)
Definition raised_data := Source.raised_data.
Definition data_comp := Source.data_comp.
Definition data_id := Source.data_id.
Definition asked := Source.asked.
Definition asked_ren := Source.asked_ren.
Definition demand_ren := Source.demand_ren.
Definition support_ren := Source.support_ren.
Definition row_ren := Source.row_ren.
Definition rows_ren := Source.rows_ren.
Definition frame_comp := Source.frame_comp.
Section Physical.
Variables (obs:S0.observation) (method:methods obs).
Definition leaf_branch := @Source.leaf_branch obs (physical_methods method).
Definition simple := @Source.simple obs (physical_methods method).
Definition actual := @Source.actual obs (physical_methods method).
Definition structural := @Source.structural obs (physical_methods method).
Definition critical := @Source.critical obs (physical_methods method).
Definition carry_critical := @Source.carry_critical obs (physical_methods method).
Definition stage := @Source.stage obs (physical_methods method).
Definition Stage := @Source.Stage obs (physical_methods method).
Definition ready := @Source.ready obs (physical_methods method).
Definition cases := @Source.cases obs (physical_methods method).
Definition height := @Source.height obs (physical_methods method).
Definition previous := @Source.previous obs (physical_methods method).
Definition carry := @Source.carry obs (physical_methods method).
Definition here_critical := @Source.here_critical obs (physical_methods method).
Definition literal := @Source.literal obs (physical_methods method).
Definition support := @Source.support obs (physical_methods method).
Definition dispatch := @Source.dispatch obs (physical_methods method).
Definition original_typing := @Source.original_typing obs (physical_methods method).
End Physical.
End ArithmeticFusedStagedDispatch.
