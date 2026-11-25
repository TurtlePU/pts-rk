(** An internal bound on descent through the literal normalized typing rules.
    The root lists every possible judgment code. Each rule instance reads its
    recursive premises in a least table with one fewer available slot. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticFormulaActions ArithmeticBoundedDigits ArithmeticFormulaSubstitution ArithmeticSubstitutionComposition ArithmeticBoundedBlockSubstitution ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticDigitSubstitution ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoiceActions ArithmeticFiniteComprehension
  ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticPositiveSyntax ArithmeticPositiveActions
  ArithmeticPositiveClosureSyntax ArithmeticPositiveMonotonicity ArithmeticFiniteLeastRelation
  ArithmeticFiniteRowPool ArithmeticLeastRowDescent ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeInstanceSyntax ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCheckerFacts
  ArithmeticCheckerProgram ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticMultiplicationOrder
  ArithmeticExponentLaws ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments
  ArithmeticGroundHornSyntax ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticWitnessAssignments ArithmeticClauseRenaming ArithmeticPositiveInterpretation.
Module ArithmeticTypingRowDescent.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
  ArithmeticFiniteRowPool.ArithmeticFiniteRowPool ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation program := ArithmeticNormalizedProgram.program.
Local Abbreviation restrict := ArithmeticLeastRowDescent.restrict.
Local Abbreviation rn := rename_term.

Definition carrier O := Succ (normal_bound O).
Definition pool_limit O := Add (storage (carrier O) (carrier O)) (capacity (carrier O)).
Definition operator O := ArithmeticRelativeHornSyntax.operator program
  (shift_term (normal_bound O)) (shift_term (syntax_table O)) (shift_term (Succ (syntax_bound O))).
Definition labels T n k := listed (shift_term T) (shift_term n) (shift_term k) (Var 0).
Definition restricted O T k := restrict (operator O) (labels T (carrier O) k).
Definition instance_at O L x := ArithmeticRelativeHornActions.program_at program (normal_bound O)
  (syntax_table O) (Succ (syntax_bound O)) L (carrier O) x.
Definition state O k T L := And (filled T (carrier O) k) (least (restricted O T k) L (carrier O)).
Definition point step O k x T L := And (state O k T L)
  (if step : bool then instance_at O L x else member L x).
Definition result step O k x := exists_block 2 (pool_limit O)
  (point step (up_parameters 2 O) (up 2 k) (up 2 x) (Var 1) (Var 0)).

Lemma labels_inst T n k x : inst x (labels T n k) = listed T n k x.
Proof. unfold labels,inst;rewrite listed_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma labels_ren T n k f : rename_formula (lift_rename f) (labels T n k) =
  labels (rn f T) (rn f n) (rn f k).
Proof. unfold labels;rewrite listed_ren,!rename_shift;reflexivity. Qed.
Lemma labels_sub T n k f : subst_formula (lift_subst f) (labels T n k) =
  labels (subst_term f T) (subst_term f n) (subst_term f k).
Proof. unfold labels;rewrite listed_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma restricted_ren O T k f : rename (lift_rename f) (restricted O T k) =
  restricted (rename_parameters f O) (rn f T) (rn f k).
Proof. unfold restricted,restrict,operator;cbn [rename];rewrite ArithmeticRelativeHornActions.operator_rename,labels_ren;reflexivity. Qed.
Lemma restricted_sub O T k f : substitute (lift_subst f) (restricted O T k) =
  restricted (subst_parameters f O) (subst_term f T) (subst_term f k).
Proof. unfold restricted,restrict,operator;cbn [substitute];rewrite ArithmeticHornModelSubstitution.relative_operator_subst,labels_sub;reflexivity. Qed.
Lemma restricted_bounded O T k : bounded_expression (restricted O T k).
Proof. apply bounded_both;[apply bounded_guard,listed_bounded|apply ArithmeticRelativeHornSyntax.operator_bounded]. Qed.
Lemma state_ren O k T L f : rename_formula f (state O k T L) =
  state (rename_parameters f O) (rn f k) (rn f T) (rn f L).
Proof. unfold state;cbn [rename_formula];rewrite filled_ren,least_rename,restricted_ren;reflexivity. Qed.
Lemma state_sub O k T L f : subst_formula f (state O k T L) =
  state (subst_parameters f O) (subst_term f k) (subst_term f T) (subst_term f L).
Proof.
  unfold state,filled;cbn [subst_formula];rewrite before_subst,slot_sub,!ArithmeticDigitSubstitution.lift_shift,
    ArithmeticLeastModelSubstitution.least_subst,restricted_sub;reflexivity.
Qed.
Local Lemma subst_instance A x f : subst_formula f (inst x A) =
  inst (subst_term f x) (subst_formula (lift_subst f) A).
Proof. rewrite ArithmeticBoundedBlockSubstitution.body_inst. unfold inst;
  rewrite ArithmeticSubstitutionComposition.formula_comp. apply subst_formula_ext;intros [|i];reflexivity. Qed.
Lemma instance_sub O L x f : subst_formula f (instance_at O L x) =
  instance_at (subst_parameters f O) (subst_term f L) (subst_term f x).
Proof. unfold instance_at,ArithmeticRelativeHornActions.program_at;
  rewrite subst_instance,formula_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
    !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma point_sub step O k x T L f : subst_formula f (point step O k x T L) =
  point step (subst_parameters f O) (subst_term f k) (subst_term f x) (subst_term f T) (subst_term f L).
Proof. destruct step;unfold point;cbn [subst_formula];rewrite state_sub,?instance_sub,?member_subst;reflexivity. Qed.
Lemma point_ren step O k x T L f : rename_formula f (point step O k x T L) =
  point step (rename_parameters f O) (rn f k) (rn f x) (rn f T) (rn f L).
Proof. destruct step;unfold point,instance_at;cbn [rename_formula];rewrite state_ren,
  ?ArithmeticRelativeInstanceSyntax.program_at_rename,?member_rename;reflexivity. Qed.
Lemma result_ren step O k x f : rename_formula f (result step O k x) =
  result step (rename_parameters f O) (rn f k) (rn f x).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,
  up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub step O k x f : subst_formula f (result step O k x) =
  result step (subst_parameters f O) (subst_term f k) (subst_term f x).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,up_parameters_subst,
  !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.

Definition introduce_point G step O k x T L
  (ht : derives G (Le T (pool_limit O))) (hl : derives G (Le L (pool_limit O)))
  (h : derives G (point step O k x T L)) : derives G (result step O k x).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun i => match i with 0 => L | _ => T end)).
  - intros [|[|i]] hi;try lia;assumption.
  - rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact h.
Defined.
Definition use_point G step O k x X (h : derives G (result step O k x))
  (use : forall J f, (forall A, derives G A -> derives J (rename_formula f A)) -> forall T L,
    derives J (Le T (pool_limit (rename_parameters f O))) ->
    derives J (Le L (pool_limit (rename_parameters f O))) ->
    derives J (point step (rename_parameters f O) (rn f k) (rn f x) T L) ->
    derives J (rename_formula f X)) : derives G X.
Proof.
  unfold result in h;eapply (eliminate 2 (pool_limit O));[|exact h].
  eapply (use _ (fun i=>2+i) _ (Var 1) (Var 0)).
  - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (pool_limit O) G 1 ltac:(lia)).
  - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (pool_limit O) G 0 ltac:(lia)).
  - apply here.
  Unshelve. intros A d;apply under;exact (push 2 (pool_limit O) G A d).
Defined.

Definition pack G step O k x T L (hb : derives G (Le k (carrier O)))
  (ht : derives G (Le T (storage (carrier O) k))) (hl : derives G (Le L (capacity (carrier O))))
  (h : derives G (point step O k x T L)) : derives G (result step O k x).
Proof.
  eapply introduce_point;[|eapply transitive;[exact hl|apply ArithmeticDigitBounds.extend_left]|exact h].
  eapply transitive;[exact ht|]. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
  apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,hb.
Defined.

Definition full G T n (all_slots : derives G (rows identity_matrix T (Succ n) n n)) :
  derives G (before (labels T n n) n).
Proof.
  pose proof (renaming _ _ S all_slots) as occupied;rewrite ArithmeticFiniteChoiceActions.rows_rename in occupied.
  apply all_intro,imp_intro,imp_intro;eapply list_at;[apply here|].
  eapply identity_cell;[relax occupied|apply here].
Defined.
Definition cover G T U n j k x (copied : derives G (rows (copy_matrix T n j k) U (Succ n) n k))
  (hj : derives G (Le (Succ j) (Succ k))) (hx : derives G (cell T n j x)) :
  derives G (ArithmeticLeastRowDescent.covers (labels T n (Succ k)) (labels U n k) n x).
Proof.
  pose proof (renaming _ _ S copied) as pr;rewrite ArithmeticFiniteChoiceActions.rows_rename,matrix_ren in pr.
  pose proof (renaming _ _ S hj) as pj. pose proof (renaming _ _ S hx) as px;rewrite cell_ren in px.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply keep;[relax pr|relax pj|relax px|apply here].
Defined.
Local Definition moved G J f := forall A, derives G A -> derives J (rename_formula f A).
Local Definition with_pool G R n k X (choice : derives G (collection R n k))
  (use : forall J f, moved G J f -> forall T, derives J (Le T (storage (rn f n) (rn f k))) ->
    derives J (rows (rename_formula (lift_rename (lift_rename f)) R) T (Succ (rn f n)) (rn f n) (rn f k)) ->
    derives J (rename_formula f X)) : derives G X.
Proof.
  eapply ex_elim;[exact choice|]. eapply (use _ S _ (Var 0));
    [eapply and_left;apply here|eapply and_right;eapply and_right;apply here].
  Unshelve. intros A h;apply under;exact (renaming _ _ S h).
Defined.
Local Definition with_least G O T k X
  (use : forall J f, moved G J f -> forall L, derives J (Le L (capacity (carrier (rename_parameters f O)))) ->
    derives J (least (restricted (rename_parameters f O) (rn f T) (rn f k)) L (carrier (rename_parameters f O))) ->
    derives J (rename_formula f X)) : derives G X.
Proof.
  eapply ex_elim;[exact (ArithmeticFiniteLeastRelation.construct_least _ (restricted O T k) (carrier O)
    (restricted_bounded _ _ _))|]. eapply (use _ S _ (Var 0));[eapply and_left;apply here|].
  rewrite <-restricted_ren;eapply and_right;apply here.
  Unshelve. intros A h;apply under;exact (renaming _ _ S h).
Defined.
Local Ltac carry mv h name law := pose proof (mv _ h) as name;rewrite law in name.

(** Starting from the actual unfiltered model selects both finite codes. *)
Definition initialize G O x (mo : derives G (conditions O)) (hx : derives G (Le (Succ x) (carrier O)))
  (row : derives G (member (normal_table O) x)) : derives G (result false O (carrier O) x).
Proof.
  eapply with_pool;[exact (initial G (carrier O))|]. intros J f mv T ht cells;rewrite result_ren.
  carry mv mo hm conditions_rename. carry mv row hr member_rename. pose proof (mv _ hx) as hb.
  pose proof (full _ _ _ cells) as all_rows. pose proof (filled_rows _ _ _ _ _ cells) as filled0.
  eapply (with_least J (rename_parameters f O) T (rn f (carrier O))).
  intros K g mv' L hl model;rewrite result_ren.
  carry mv' all_rows listed0 before_rename;rewrite labels_ren in listed0.
  carry mv' filled0 filled1 filled_ren. carry mv' hm original conditions_rename. carry mv' hr accepted member_rename.
  eapply pack;[apply reflexive|exact (mv' _ ht)|exact hl|]. apply and_intro;[apply and_intro;assumption|].
  eapply ArithmeticPositiveMonotonicity.use_included;[|exact (mv' _ hb)|exact accepted].
  eapply ArithmeticLeastRowDescent.full_pool;[exact (normal_model _ _ original)|exact listed0|exact hl|exact model].
Defined.
Local Definition with_slot G T n k x X (present : derives G (listed T n k x))
  (use : forall J f, moved G J f -> forall i, derives J (Le (Succ i) (rn f k)) ->
    derives J (cell (rn f T) (rn f n) i (rn f x)) -> derives J (rename_formula f X)) : derives G X.
Proof.
  eapply ex_elim;[exact present|]. eapply (use _ S _ (Var 0));
    [eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
  Unshelve. intros A h;apply under;exact (renaming _ _ S h).
Defined.

Definition expose G O k T L x (bound : derives G (Le (Succ k) (carrier O)))
  (parent : derives G (state O (Succ k) T L)) (hx : derives G (Le (Succ x) (carrier O)))
  (row : derives G (member L x)) : derives G (result true O k x).
Proof.
  pose proof (ArithmeticLeastRowDescent.invert G (operator O) (labels T (carrier O) (Succ k)) L (carrier O) x
    (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _) (listed_bounded _ _ _ _)
    (and_right _ _ _ parent) hx row) as inv.
  pose proof (and_left _ _ _ inv) as label;rewrite labels_inst in label.
  eapply with_slot;[exact label|]. intros J f mv j hj cell0;rewrite result_ren.
  carry mv parent st state_ren. carry mv row accepted member_rename.
  pose proof (mv _ hx) as xb. pose proof (mv _ bound) as kb.
  eapply with_pool;[exact (swap_last J _ _ j (rn f k) (and_left _ _ _ st))|].
  intros K g mv' U hu copied;rewrite result_ren,matrix_ren in *.
  carry mv' cell0 old_cell cell_ren.
  pose proof (cover _ _ _ _ _ _ _ copied (mv' _ hj) old_cell) as coverage.
  pose proof (filled_rows _ _ _ _ _ copied) as filled0.
  carry mv' st st' state_ren. carry mv' accepted row' member_rename.
  pose proof (mv' _ xb) as xb'. pose proof (mv' _ kb) as kb'.
  eapply (with_least K (rename_parameters g (rename_parameters f O)) U (rn g (rn f k))).
  intros J' h mv'' L' hl child;rewrite result_ren.
  carry mv'' filled0 fc filled_ren. carry mv'' st' old_state state_ren. carry mv'' row' old_row member_rename.
  pose proof (mv'' _ coverage) as cover'. unfold ArithmeticLeastRowDescent.covers in cover'.
  rewrite before_rename in cover';cbn [rename_formula rename_term] in cover';rewrite !labels_ren,rename_shift in cover'.
  eapply pack;[eapply transitive;[apply successor_right,reflexive|exact (mv'' _ kb')]|exact (mv'' _ hu)|exact hl|].
  apply and_intro;[apply and_intro;assumption|].
  exact (ArithmeticLeastRowDescent.descend _ _ _ _ _ _ _ _
    (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _) (listed_bounded _ _ _ _)
    (and_right _ _ _ old_state) (mv'' _ xb') old_row cover' hl child).
Defined.

Definition empty_row G O T L x (parent : derives G (state O Zero T L))
  (hx : derives G (Le (Succ x) (carrier O))) (row : derives G (member L x)) : derives G Bot.
Proof.
  pose proof (and_left _ _ _ (ArithmeticLeastRowDescent.invert G (operator O) (labels T (carrier O) Zero)
    L (carrier O) x (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _) (listed_bounded _ _ _ _)
    (and_right _ _ _ parent) hx row)) as label;rewrite labels_inst in label.
  eapply ex_elim;[exact label|].
  eapply imp_elim;[apply arithmetic,successor_nonzero|].
  eapply forward;[apply arithmetic,order_zero|eapply and_left;eapply and_right;apply here].
Defined.

Definition expose_row G O k x (bound : derives G (Le (Succ k) (carrier O)))
  (hx : derives G (Le (Succ x) (carrier O))) (h : derives G (result false O (Succ k) x)) :
  derives G (result true O k x).
Proof.
  eapply use_point;[exact h|]. intros J f mv T L ht hl parent;rewrite result_ren.
  eapply expose;[exact (mv _ bound)|eapply and_left;exact parent|exact (mv _ hx)|eapply and_right;exact parent].
Defined.
Definition no_row G O x (hx : derives G (Le (Succ x) (carrier O))) (h : derives G (result false O Zero x)) :
  derives G Bot.
Proof.
  eapply use_point;[exact h|]. intros J f mv T L ht hl parent.
  eapply empty_row;[eapply and_left;exact parent|exact (mv _ hx)|eapply and_right;exact parent].
Defined.

Definition original_rows G O k T L (mo : derives G (conditions O)) (st : derives G (state O k T L)) :
  derives G (ArithmeticPositiveMonotonicity.included L (normal_table O) (carrier O)).
Proof.
  eapply ArithmeticLeastRowDescent.included_original;[eapply and_right;exact st|].
  apply ArithmeticFiniteLeastRelation.least_closed;exact (normal_model _ _ mo).
Defined.
Definition from_typing G O d C t A (mo : derives G (conditions O))
  (ty : derives G (ArithmeticTypedEnvironmentSyntax.typing O d C t A)) :
  derives G (result false O (carrier O) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [d;C;t;A])).
Proof. eapply initialize;[exact mo|eapply and_left;exact ty|eapply and_right;exact ty]. Defined.

Lemma state_bounded O k T L : bounded (state O k T L).
Proof. apply bounded_and;[unfold filled,before,slot;apply bounded_all,bounded_imp;
  [constructor|apply bounded_ex,ArithmeticBoundedDigits.digit_bounded]
  |apply ArithmeticLeastModelSubstitution.least_bounded,restricted_bounded]. Qed.
Lemma result_bounded step O k x : bounded (result step O k x).
Proof.
  apply exists_bounded,bounded_and;[apply state_bounded|]. destruct step;[|apply ArithmeticBoundedDigits.digit_bounded].
  apply substitution_bounded,formula_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
Qed.
End ArithmeticTypingRowDescent.
Print Assumptions ArithmeticTypingRowDescent.from_typing.
Print Assumptions ArithmeticTypingRowDescent.expose.
Print Assumptions ArithmeticTypingRowDescent.empty_row.
Print Assumptions ArithmeticTypingRowDescent.original_rows.
