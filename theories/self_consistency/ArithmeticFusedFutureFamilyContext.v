(** Transport the actual frame and numerical guards through bounded witness
    scopes. Every field is an existing model, frame, or arithmetic fact;
    no recursive closure or output existence is part of this record. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFuturePhysicalChild ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureFamilyLeaves
 ArithmeticFusedFutureFamilyActions ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyBounds
 ArithmeticJointWorkerReserve ArithmeticJointWorkerStorage ArithmeticSupportedLiftActions ArithmeticFiniteSetActions.
Module ArithmeticFusedFutureFamilyContext.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term.
Definition helpers s:=ArithmeticJointWorkerReserve.helper_limit
 (ArithmeticFusedFutureBinderChoice.base (origin s) (worker s))
 (ArithmeticFusedFutureBinderChoice.logarithm (worker s) (original_ctx s) (original_target s)) (duration s) (duration s).
Definition data s:=ArithmeticJointWorkerReserve.data_limit
 (ArithmeticFusedFutureBinderChoice.logarithm (worker s) (original_ctx s) (original_target s)) (duration s).
Definition capacities s w Z:=And (Le (helpers s) Z) (And (Le (data s) Z)
 (And (Le (duration s) Z) (And (Le (ArithmeticFusedFutureLiftedBudget.width w (duration s)) Z)
 (Le (ArithmeticFusedFutureTypedBinder.reserve s) Z)))).
Inductive guard:=OriginModel|Funding|Started|Retained|SourceFloor|Profile|Window|RootWf|TimeRoom|Capacities.
Definition law s v w Z i:=match i with
 |OriginModel=>conditions (origin s)
 |Funding=>ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)
 |Started=>start s v
 |Retained=>stored_for true s v
 |SourceFloor=>Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w
 |Profile=>ArithmeticFusedFutureBinderReturn.state s v w
 |Window=>ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v))
 |RootWf=>ArithmeticFusedFutureFamilyBinder.root s (target_depth v)
 |TimeRoom=>Le (Add (ArithmeticFusedFutureBinderChoice.source (origin s)) (remaining v)) (duration s)
 |Capacities=>capacities s w Z
 end.
Record ready G s v w Z:=Ready {
 width_eq:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s);
 bound_eq:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s);
 price_eq:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s);
 clock_eq:tick v=passed v;
 facts:forall i,derives G (law s v w Z i);
 fields:forall i,i<16->derives G (Le (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) v i) Z) }.
Arguments width_eq {G s v w Z} _.
Arguments bound_eq {G s v w Z} _.
Arguments price_eq {G s v w Z} _.
Arguments clock_eq {G s v w Z} _.
Arguments facts {G s v w Z} _ _.
Arguments fields {G s v w Z} _ _ _.
Lemma helpers_ren s f:rn f (helpers s)=helpers (move_setup f s).
Proof. unfold helpers;rewrite ArithmeticSupportedLiftActions.helper_limit_rename,
 ArithmeticFusedFutureBinderChoice.base_ren,ArithmeticFusedFutureBinderChoice.log_ren;reflexivity. Qed.
Lemma data_ren s f:rn f (data s)=data (move_setup f s).
Proof. unfold data;rewrite ArithmeticSupportedLiftActions.data_limit_rename,ArithmeticFusedFutureBinderChoice.log_ren;reflexivity. Qed.
Lemma reserve_ren s f:rn f (ArithmeticFusedFutureTypedBinder.reserve s)=ArithmeticFusedFutureTypedBinder.reserve (move_setup f s).
Proof.
 change (rn f (ArithmeticJointWorkerStorage.ceiling (helpers s) (data s))=
  ArithmeticJointWorkerStorage.ceiling (helpers (move_setup f s)) (data (move_setup f s))).
 unfold ArithmeticJointWorkerStorage.ceiling,ArithmeticFiniteSetActions.capacity;cbn [rename_term].
 rewrite helpers_ren,data_ren;reflexivity.
Qed.
Lemma capacities_ren s w Z f:rename_formula f (capacities s w Z)=capacities (move_setup f s) (rn f w) (rn f Z).
Proof. unfold capacities;cbn [rename_formula];rewrite helpers_ren,data_ren,ArithmeticFusedFutureLiftedBudget.width_ren,reserve_ren;reflexivity. Qed.
Lemma root_ren s n f:rename_formula f (ArithmeticFusedFutureFamilyBinder.root s n)=
 ArithmeticFusedFutureFamilyBinder.root (move_setup f s) (rn f n).
Proof. unfold ArithmeticFusedFutureFamilyBinder.root;rewrite ArithmeticNormalizedFacts.fact_rename,<-target_ren;reflexivity. Qed.
Lemma law_ren s v w Z i f:rename_formula f (law s v w Z i)=law (move_setup f s) (move_frame f v) (rn f w) (rn f Z) i.
Proof.
 destruct i;cbn [law].
 - apply conditions_rename.
 - apply ArithmeticFusedFutureCompactChoice.funded_ren.
 - apply start_ren.
 - apply stored_ren_for.
 - cbn [rename_formula];rewrite ArithmeticFusedFutureFamilyLeaves.floor_ren,class_ren;reflexivity.
 - unfold ArithmeticFusedFutureBinderReturn.state;rewrite ArithmeticFusedFutureFamilyActions.profile_ren;
   reflexivity.
 - rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypingOffsetReamount.at_amount_rename,target_ren;reflexivity.
 - apply root_ren.
 - cbn [rename_formula rename_term];rewrite ArithmeticFusedFutureBinderChoice.source_ren;reflexivity.
 - apply capacities_ren.
Qed.
Lemma coordinates_ren s v i f:rn f (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) v i)=
 ArithmeticFusedFutureFamilyInstance.coordinates (physical (move_setup f s)) (move_frame f v) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]];reflexivity. Qed.
Definition transport G J f s v w Z (move:forall X,derives G X->derives J (rename_formula f X))
 (M:ready G s v w Z):ready J (move_setup f s) (move_frame f v) (rn f w) (rn f Z).
Proof.
 constructor.
 - change (rn f (width s)=ArithmeticFusedFutureLiftedBudget.width (rn f w) (rn f (duration s))).
   rewrite (width_eq M),ArithmeticFusedFutureLiftedBudget.width_ren;reflexivity.
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite (bound_eq M),ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - change (rn f (price s)=ArithmeticFusedFuturePhysicalAssembly.credit_limit (rn f (bound s))).
   rewrite (price_eq M),ArithmeticFusedFutureGuardedCompletion.credit_ren;reflexivity.
 - change (rn f (tick v)=rn f (passed v));rewrite (clock_eq M);reflexivity.
 - intro i;rewrite <-law_ren;apply move,facts,M.
 - intros i hi;rewrite <-coordinates_ren;exact (move _ (fields M i hi)).
Defined.
End ArithmeticFusedFutureFamilyContext.
Print Assumptions ArithmeticFusedFutureFamilyContext.transport.
