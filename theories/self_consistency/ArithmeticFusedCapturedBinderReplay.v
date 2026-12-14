(** The argument selected in the larger window retains its two operational
    witnesses. Every shift of that pair under the captured prefix has guarded
    typing for all insertions rooted at the argument's physical depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticOffsetSubstitutionWitnesses ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedClosurePrefixShift ArithmeticFusedEnvironmentWidth ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedEntries ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureWindow ArithmeticFusedFutureAnchor ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureEntry
 ArithmeticRelativeHornActions ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureLiftedBudget ArithmeticWorkerConstructionSetup ArithmeticFusedSourceRange ArithmeticTypingRowDescent ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedComputedPrefixReplay ArithmeticFusedApplicationRange.
Module ArithmeticFusedCapturedBinderReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module Wd:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module C:=ArithmeticFusedComputedPrefixReplay.ArithmeticFusedComputedPrefixReplay.
Module Win:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Module Gd:=ArithmeticFusedFutureGuardedResult.ArithmeticFusedFutureGuardedResult.
Module App:=ArithmeticFusedApplicationRange.ArithmeticFusedApplicationRange.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation price0 s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)).
Local Abbreviation root_data:=ArithmeticFusedFutureGuardedEntries.root_data.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation rn:=rename_term.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext D A:=(binary StructuralCodes.GExtend D A).
Local Abbreviation sort g:=(unary StructuralCodes.TSort g).
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation ty P:=(ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout P)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].

Definition shifted P n a X e m u V y B:=Imp (off P Zero a u y) (Imp (off P Zero a V B)
  (Wd.all (Wd.Parameters P n e m) (Add n a) X y B)).
Definition replay P n a X e m u V:=alls 2 (Q.offset_bound P)
  (shifted (Q.up_parameters 2 P) (up 2 n) (up 2 a) (up 2 X) (up 2 e) (up 2 m)
    (up 2 u) (up 2 V) (Var 1) (Var 0)).
Lemma shifted_sub P n a X e m u V y B f:subst_formula f (shifted P n a X e m u V y B)=
  shifted (Q.subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f X) (subst_term f e) (subst_term f m)
  (subst_term f u) (subst_term f V) (subst_term f y) (subst_term f B).
Proof. unfold shifted;cbn [subst_formula];rewrite !ArithmeticTypingOffsetOrigin.offset_subst,Wd.all_sub;reflexivity. Qed.
Lemma replay_bounded P n a X e m u V:bounded (replay P n a X e m u V).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;
  [apply ArithmeticCheckerFacts.fact_bounded|apply Wd.all_bounded]]. Qed.
Definition keep G P r n D a X e m u V (prefix:derives G (root_data P n D a X e)) (root:derives G (Le r n))
  (su:derives G (sc P n u)) (sv:derives G (sc P n V))
  (prior:derives G (Wd.all (Wd.Parameters P r (Add a e) m) n D u V)) :
  derives G (replay P n a X e m u V).
Proof.
  pose proof (C.later_root G P r n (Add a e) m n D u V root prior) as local_ih.
  pose (box:=Q.offset_bound P).
  pose proof (push 2 box G _ local_ih) as ih;pose proof (push 2 box G _ prefix) as pre.
  pose proof (push 2 box G _ su) as us;pose proof (push 2 box G _ sv) as vs.
  unfold raise in ih,pre,us,vs;rewrite Wd.all_ren in ih;rewrite ArithmeticFusedFutureGuardedEntries.root_ren in pre.
  rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in us,vs.
  apply introduce,imp_intro,imp_intro.
  eapply (C.at_root _ (Q.up_parameters 2 P) (up 2 n) (up 2 D) (up 2 a) (up 2 X) (up 2 e) (up 2 m)
    (up 2 u) (up 2 V) (Var 1) (Var 0));[apply under,under;exact pre|apply under,under;exact us
    |apply under,under;exact vs|apply under,here|apply here|apply under,under;exact ih].
Defined.
Definition use_pair G P n a X e m u V y B (h:derives G (replay P n a X e m u V))
  (hu:derives G (off P Zero a u y)) (hv:derives G (off P Zero a V B)) :
  derives G (Wd.all (Wd.Parameters P n e m) (Add n a) X y B).
Proof.
  pose (f:=fun i=>match i with 0=>B|_=>y end).
  assert (hb:forall i,i<2->derives G (Le (f i) (Q.offset_bound P))).
  { intros [|[|i]] hi;try lia;apply ArithmeticDiscreteOrder.reflects;
    first [exact (ArithmeticCheckerFacts.field_bound _ _ _ Shift [Zero;a;u;y] 3 hu)
          |exact (ArithmeticCheckerFacts.field_bound _ _ _ Shift [Zero;a;V;B] 3 hv)]. }
  pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ f hb h) as take.
  rewrite shifted_sub,Q.parameters_assign,!ArithmeticLocalAssignments.assign_up in take.
  exact (imp_elim _ _ _ (imp_elim _ _ _ take hu) hv).
Defined.

Definition transferred s v a X e t A I u V :=
  let next:=Win.narrow v (Add a e) I in And (Gd.point (local s next) (worlds s next) t A u V)
  (And (replay (target s) (depth v) a X e (price0 s) u V)
    (And (ArithmeticOffsetSubstitutionWitnesses.one (Q.substitutions (target s)) Zero a u)
         (ArithmeticOffsetSubstitutionWitnesses.one (Q.substitutions (target s)) Zero a V))).
Definition returned s v a X e t A I := exists_block 2 (price0 s)
  (transferred (move_setup (fun i=>2+i) s) (move_frame (fun i=>2+i) v) (up 2 a) (up 2 X)
    (up 2 e) (up 2 t) (up 2 A) (up 2 I) (Var 1) (Var 0)).
Definition answer s v a X e t A := exists_block 1 (App.capacity s)
  (And (Win.point (move_setup Datatypes.S s) (move_frame Datatypes.S v) (up 1 (Add a e)) (Var 0))
    (returned (move_setup Datatypes.S s) (move_frame Datatypes.S v) (up 1 a) (up 1 X) (up 1 e) (up 1 t) (up 1 A) (Var 0))).
Definition costed G s v a X e t A I u V
  (prefix:derives G (root_data (target s) (depth v) (context v) a X e))
  (start0:derives G (start s (Win.narrow v (Add a e) I)))
  (p:derives G (Gd.point (local s (Win.narrow v (Add a e) I)) (worlds s (Win.narrow v (Add a e) I)) t A u V)):
  derives G (transferred s v a X e t A I u V).
Proof.
  pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ start0)))) as frame0.
  pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame0)))) as base.
  pose proof (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ p)))) as su.
  pose proof (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ p))))) as sv.
  assert (extent:derives G (Le a (Q.amount (target s)))) by
    (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field prefix]).
  pose proof (and_left _ _ _ prefix) as valid.
  apply and_intro;[exact p|apply and_intro].
  2: { apply and_intro; eapply ArithmeticOffsetSubstitutionWitnesses.construct_one;
    first [exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ valid)
          |exact (transitive _ _ _ _ extent (ArithmeticTypingOffsetModels.amount_input_bound _ _ valid))
          |apply zero|exact su|exact sv]. }
  eapply (keep _ (target s) (target_depth v) (depth v) (context v) a X e (price0 s));
    [exact prefix| |exact su|exact sv|exact (and_right _ _ _ p)].
  eapply right_equality;[apply symmetry;field base|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition at_table G s v a X e t A I (prefix:derives G (root_data (target s) (depth v) (context v) a X e))
  (h:derives G (App.selected s v (Add a e) t A I)) : derives G (returned s v a X e t A I).
Proof.
  pose (B:=price0 s). pose proof (push 2 B G _ prefix) as pre;unfold raise in pre;
    rewrite ArithmeticFusedFutureGuardedEntries.root_ren,target_ren in pre.
  pose proof (push 2 B G _ (and_right _ _ _ (and_left _ _ _ h))) as started;
    unfold raise in started;rewrite start_ren,Win.narrow_ren in started.
  unfold returned;eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact (and_right _ _ _ h)].
  eapply costed;[apply under;exact pre|apply under;exact started|].
  match goal with |- derives (?p :: ?J) _ =>
    pose proof (here J p) as pair;
    change (derives (p::J) (Gd.point (F.ren (fun i=>2+i) (local s (Win.narrow v (Add a e) I)))
      (Wd.ren (fun i=>2+i) (worlds s (Win.narrow v (Add a e) I))) (up 2 t) (up 2 A) (Var 1) (Var 0))) in pair end.
  rewrite local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,Win.narrow_ren in pair.
  exact pair.
Defined.
Definition from_argument G s v a X e t A data
  (prefix:derives G (ArithmeticFusedFutureAnchor.start (target s) (depth v) (context v) a X e data))
  (h:derives G (App.answer s v (Add a e) t A)) : derives G (answer s v a X e t A).
Proof.
  pose proof (ArithmeticFusedFutureAnchor.construct G (target s) (depth v) (context v) a X e data prefix) as rooted.
  change (derives G (root_data (target s) (depth v) (context v) a X e)) in rooted.
  pose proof (push 1 (App.capacity s) G _ rooted) as pre;unfold raise in pre;
    rewrite ArithmeticFusedFutureGuardedEntries.root_ren,target_ren in pre.
  unfold answer;eapply (ArithmeticBoundedBlockMapping.map_block 1 (App.capacity s));[|exact h].
  apply and_intro;[eapply and_left;apply here|eapply at_table;[apply under;exact pre|apply here]].
Defined.
(** The existing concrete binder construction gives its typed prefix in the
    current local window. The scope, lookup and head fields have the same
    observers in the physical target. Only the amount bound changes. *)
Definition physical_prefix G s v a X e data (started:derives G (start s v))
  (pre:derives G (ArithmeticFusedFutureAnchor.start
    (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v))
    (depth v) (context v) a X e data)) :
  derives G (ArithmeticFusedFutureAnchor.start (target s) (depth v) (context v) a X e data).
Proof.
  apply and_intro;[exact (Win.prefix G s v started)|].
  apply and_intro;[field pre|apply and_intro;[field pre|apply and_intro;[|field pre]]].
  eapply transitive;[field pre|].
  change (derives G (Le (remaining v) (duration s))).
  eapply transitive;[apply ArithmeticDigitBounds.extend_left|field started].
Defined.
(** Use the real argument premise in the fifteen-variable clause context.
    The requested extent is one and its cost follows for every captured bound. *)
Section SourceApplication.
Variables (G:list formula) (original:setup) (k0 n0 available w Z:term) (a:nat->term).
Let s:=move_setup (fun i=>15+i) original.
Let v:=ArithmeticFusedFutureFamilyInstance.at_frame k0 n0 available a (Var 0) (Var 1).
Variables (j M pool L x e ann data scope I:term).
Let K:=App.family s v w Z.
Let D0:=depth v.
Let X:=ext (context v) ann.
Definition one_binder
  (matrix:derives G (ArithmeticRelativeHornActions.matrix ArithmeticNormalizedProgram.typing_application
     (syntax_table (origin original)) (Succ (syntax_bound (origin original))) L (ArithmeticTypingRowDescent.carrier (origin original)) x))
  (ih:derives G (ArithmeticFusedSourceRange.stage K M available j))
  (rows:derives G (ArithmeticTypingRowDescent.state (origin s) j pool (up 15 L)))
  (bp:derives G (Le pool (ArithmeticTypingRowDescent.pool_limit (origin s))))
  (bl:derives G (Le (up 15 L) (ArithmeticTypingRowDescent.pool_limit (origin s))))
  (span:derives G (Le (ArithmeticFusedSourceRange.reserve e M (Succ j)) available))
  (bounds:forall i,i<15->derives G (Le (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) v i) Z))
  (started:derives G (start s v)) (kept:derives G (stored_for true s v))
  (live:derives G (ArithmeticFusedFutureLiftedBudget.state (ArithmeticWorkerConstructionSetup.source (worker s))
    (physical s) w (passed v) D0 (arity v) (env v)))
  (normal:derives G (ArithmeticFusedFutureFrameFamily.normal K (arity v) (binary StructuralCodes.TApp (Var 2) (Var 3))))
  (prefix:derives G (ArithmeticFusedClosurePrefixShift.frame
    (ArithmeticTypingOffsetReamount.at_amount (target s) available (insertion v)) (interpretation s)
    (ArithmeticFusedAtomicAppendBudget.budget (bound s)) D0 (context v) ann e data scope I)) :
  derives G (answer s v one X e (Var 3) (Var 4)).
Proof.
  eapply from_argument;[exact (physical_prefix G s v one X e data started (and_left _ _ _ prefix))|].
  eapply (App.argument G s v w Z M j pool (up 15 L) e one (Var 3) (Var 4));[exact ih|exact rows|exact bp|exact bl| | |exact span
    |reflexivity|exact bounds|exact started|exact kept|exact live|exact (App.argument_normal _ s v w Z _ _ started normal)].
  - exact (App.literal_argument _ _ _ _ _ _ matrix).
  - apply ArithmeticSuccessorDeductions.successor_monotone,zero.
Defined.
End SourceApplication.

(** A maximal parent insertion at cutoff zero gives the body world at cutoff
    one. Its well-formedness uses the retained annotation's guarded typing. *)
Definition maximum G P n D e m u V ann g i I E ann' y B z U
  (saved:derives G (replay P n one (ext D ann) e m u V))
  (yu:derives G (off P Zero one u y)) (bv:derives G (off P Zero one V B))
  (model:derives G (ArithmeticTypingOffsetSetup.conditions P))
  (parent:derives G (Wd.world (Wd.Parameters P n e m) e I n D Zero E))
  (ctx:derives G (fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;D]))
  (next_ctx:derives G (fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [Succ n;ext D ann]))
  (annotation:derives G (Wd.all (Wd.Parameters P n e m) n D ann (sort g)))
  (normal:derives G (fact (Q.src_aux P) (Succ (Q.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;ann]))
  (grade:derives G (fact (Q.src_original P) (Succ (Q.src_bound P)) Natural [g;i]))
  (small:derives G (Le (sort g) (Q.src_bound P))) (bn:derives G (Le n m)) (ba:derives G (Le ann m))
  (an:derives G (off P Zero e ann ann')) (sz:derives G (off P one e y z)) (sU:derives G (off P one e B U)) :
  derives G (ty P (Add (Succ n) e) (ext E ann') z U).
Proof.
  pose (Q0:=Wd.Parameters P n e m).
  pose proof (and_right _ _ _ parent) as loc.
  pose proof (ArithmeticFusedFutureInsertionBinder.grade_shift G P e I n D Zero E g i model loc ctx grade small) as sg.
  pose proof (Wd.use G Q0 n D ann (sort g) e I Zero E ann' (sort g) annotation
    (and_intro _ _ _ parent (and_intro _ _ _ an sg))) as typed_annotation.
  pose proof (ArithmeticFusedFutureInsertionBinder.extend G P e I n D Zero E ann ann' g i model loc next_ctx an normal grade typed_annotation) as raw.
  pose proof (Wd.lift G Q0 e I n D Zero E ann ann' model parent raw next_ctx an bn ba) as child.
  pose proof (use_pair G P n one (ext D ann) e m u V y B saved yu bv) as all0.
  assert (eq:derives G (Eq (Add n one) (Succ n))).
  { eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor;apply arithmetic,addition_zero]. }
  eapply (Wd.use G Q0 (Succ n) (ext D ann) y B e I one (ext E ann') z U).
  - exact (ArithmeticFusedFutureGuardedFrame.all_depth _ Q0 (Add n one) (Succ n) _ _ _ eq all0).
  - apply and_intro;[exact child|apply and_intro;assumption].
Defined.
End ArithmeticFusedCapturedBinderReplay.
Print Assumptions ArithmeticFusedCapturedBinderReplay.from_argument.
Print Assumptions ArithmeticFusedCapturedBinderReplay.use_pair.
Print Assumptions ArithmeticFusedCapturedBinderReplay.one_binder.
Print Assumptions ArithmeticFusedCapturedBinderReplay.maximum.
