(** Construct the stronger origin in the original variable capture. The
    identity and its offset image are opened once for both replacements
    and for the proof about lookups in that same image. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetIdentityEntry
 ArithmeticOffsetIdentityEnvironment ArithmeticOffsetIdentityReplacement ArithmeticOffsetIdentityAllocation ArithmeticOffsetIdentityBudget
 ArithmeticIdentityReplaceSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin
 ArithmeticTypedOffsetPrefix ArithmeticFusedFutureOffsetEntries ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureBinderActions ArithmeticFusedFutureSourceReserve
 ArithmeticFusedClosureBudget ArithmeticFusedClosureStart ArithmeticFusedClosureCapture ArithmeticRetainedSourceClassifier
 ArithmeticRetainedSourceOrigin ArithmeticFusedCapturedSlotOrigin ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureSourceMemory ArithmeticFusedFutureComputedEntry ArithmeticFusedCapturedPrefix
 ArithmeticFusedCapturedNumerics ArithmeticJointFrameSyntax ArithmeticDigitBounds ArithmeticFusedFutureLeaves
 ArithmeticArgumentPruning ArithmeticFusedFutureVariableCapture.
Module ArithmeticFusedCapturedSlotOriginCapture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K0:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation rt:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation wr:=ArithmeticWorkerConstructionSetup.rename_parameters.
Local Abbreviation ir:=ArithmeticIdentityReplaceSetup.rename_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition result O S P W m tick k d D u V a IT:=ArithmeticFusedCapturedSlotOrigin.origin O (K0 W) S
 (rt P a IT) m tick (Add k d) D u V.
Lemma result_ren O S P W m tick k d D u V a IT f:rename_formula f (result O S P W m tick k d D u V a IT)=
 result (rename_parameters f O) (pr f S) (pr f P) (wr f W) (rn f m) (rn f tick) (rn f k) (rn f d)
 (rn f D) (rn f u) (rn f V) (rn f a) (rn f IT).
Proof. unfold result;rewrite ArithmeticFusedCapturedSlotOrigin.origin_ren,ArithmeticTypingOffsetReamount.at_amount_rename;reflexivity. Qed.
Definition facts O P m k C d u V a t B:=And (Le (normal_bound O) m)
 (And (Le a (ArithmeticTypingOffsetParameters.amount P)) (ArithmeticFusedClosureCapture.head O P k C d u V t B)).
Lemma facts_ren O P m k C d u V a t B f:rename_formula f (facts O P m k C d u V a t B)=
 facts (rename_parameters f O) (pr f P) (rn f m) (rn f k) (rn f C) (rn f d) (rn f u) (rn f V) (rn f a) (rn f t) (rn f B).
Proof. unfold facts;cbn [rename_formula];rewrite ArithmeticFusedClosureCapture.head_ren;reflexivity. Qed.

Definition from_map G O I W L P J S m h tick k C E t B d D F u V a IT
 (mapped:derives G (ArithmeticOffsetIdentityEnvironment.current O I W L P J m h k C E t B d D F))
 (head:derives G (facts O P m k C d u V a t B)):
 derives G (result O S P W m tick k d D u V a IT).
Proof.
 pose proof (and_left _ _ _ mapped) as common.
 pose proof (and_right _ _ _ (and_right _ _ _ head)) as original.
 pose proof (and_left _ _ _ original) as typed_head.
 assert (ty:derives G (typing O k C t B)) by (field typed_head).
 assert (nf:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)) by (field typed_head).
 assert (ready:derives G (ArithmeticFusedFutureOffsetEntries.ready (ArithmeticOffsetIdentityEntry.frame W L P J m h k E Zero Zero Zero))) by (field common).
 assert (within:forall i,derives G (Le (nth i [k;C;t;B] Zero) m)).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [k;C;t;B] i ty)|field head]. }
 assert (bf:derives G (Le F m)).
 { eapply transitive;[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ L d E F 2 ltac:(field mapped))|field ready]. }
 eapply (ArithmeticFusedCapturedSlotOrigin.origin_from_start G O S P W m tick k C t B d D u V F a IT).
 - apply ArithmeticWorkerConstructionSetup.source_conditions;field (and_left _ _ _ ready).
 - field head.
 - exact (within 0).
 - exact ty.
 - exact nf.
 - field (and_right _ _ _ original).
 - apply and_intro;[apply and_intro|apply and_intro;[exact (ArithmeticFusedClosureBudget.start _ m k F bf)|apply and_intro]].
   + exact (ArithmeticOffsetIdentityEnvironment.environment _ O I W L P J S m h k C E t B d D F mapped).
   + exact (ArithmeticOffsetIdentityEnvironment.images _ O I W L P J m h k C E t B d D F mapped).
   + eapply (ArithmeticOffsetIdentityReplacement.at_offset _ O I W L P J m h k C E t B t d D F u);
      [exact mapped|exact nf|exact (within 2)|field typed_head].
   + eapply (ArithmeticOffsetIdentityReplacement.at_classifier _ O I W L P J m h k C E t B d D F V);
      [exact mapped|exact (within 3)|field original].
 - exact (ArithmeticFusedCapturedSlotOrigin.mapped _ O I W L P J m h k C E t B d D F mapped).
Defined.

Definition from_body G O I W L P J S m h tick k C E t B d D u V a IT
 (mapped:derives G (ArithmeticOffsetIdentityAllocation.body O I W L P J m h k C E t B d D))
 (head:derives G (facts O P m k C d u V a t B)):
 derives G (result O S P W m tick k d D u V a IT).
Proof.
 pose proof (renaming _ _ Datatypes.S head) as hh;rewrite facts_ren in hh.
 eapply ex_elim;[exact mapped|];unfold shift_formula;rewrite result_ren.
 eapply (from_map _ (rename_parameters Datatypes.S O) (ir Datatypes.S I) (wr Datatypes.S W) (lr Datatypes.S L)
 (pr Datatypes.S P) (rename_parameters Datatypes.S J) (pr Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term tick) (shift_term k) (shift_term C) (shift_term E)
 (shift_term t) (shift_term B) (shift_term d) (shift_term D) (Var 0) (shift_term u) (shift_term V)
 (shift_term a) (shift_term IT));[eapply and_right;apply here|apply under;exact hh].
Defined.
Definition construct G O I W L P J S m h tick k C t B d D u V a IT
 (basis:derives G (ArithmeticOffsetIdentityEnvironment.basis O I W L P J m h k C t B))
 (within:derives G (Le d h)) (prefix:derives G (ArithmeticTypedOffsetPrefix.state P k C d D))
 (head:derives G (facts O P m k C d u V a t B)):
 derives G (result O S P W m tick k d D u V a IT).
Proof.
 pose proof (renaming _ _ Datatypes.S head) as hh;rewrite facts_ren in hh.
 eapply ex_elim;[exact (ArithmeticOffsetIdentityAllocation.construct G O I W L P J m h k C t B d D basis within prefix)|].
 unfold shift_formula;rewrite result_ren.
 eapply (from_body _ (rename_parameters Datatypes.S O) (ir Datatypes.S I) (wr Datatypes.S W) (lr Datatypes.S L)
 (pr Datatypes.S P) (rename_parameters Datatypes.S J) (pr Datatypes.S S)
 (shift_term m) (shift_term h) (shift_term tick) (shift_term k) (shift_term C) (Var 0)
 (shift_term t) (shift_term B) (shift_term d) (shift_term D) (shift_term u) (shift_term V)
 (shift_term a) (shift_term IT));[eapply and_right;apply here|apply under;exact hh].
Defined.

Definition funded_head G O U W L P J S w credit h tick k C t B d D u V a IT
 (mo:derives G (conditions O)) (ff:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (chosen:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w (ArithmeticFusedFutureMapChoice.visible w h) credit h))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) w))
 (within:derives G (Le d h)) (prefix:derives G (ArithmeticTypedOffsetPrefix.state P k C d D))
 (amount:derives G (Le a (ArithmeticTypingOffsetParameters.amount P)))
 (head:derives G (ArithmeticFusedClosureCapture.head O P k C d u V t B)):
 derives G (result O S P W (ArithmeticFusedFutureMapChoice.visible w h) tick k d D u V a IT).
Proof.
 assert (all:derives G (facts O P (ArithmeticFusedFutureMapChoice.visible w h) k C d u V a t B)).
 { apply and_intro;[|apply and_intro;assumption].
   eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|].
   eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|].
   eapply transitive;[exact reserve|apply ArithmeticOffsetIdentityBudget.width_visible]. }
 eapply (ArithmeticOffsetIdentityBudget.construct _ O U W L P J w credit h k C t B);
 [exact mo|exact ff|exact chosen|exact reserve|field (and_left _ _ _ head)|].
 intros H f mv I basis;rewrite result_ren,ArithmeticFusedFutureMapChoice.visible_ren.
 pose proof (mv _ all) as aa;rewrite facts_ren,ArithmeticFusedFutureMapChoice.visible_ren in aa.
 pose proof (mv _ prefix) as pp;rewrite ArithmeticTypedOffsetPrefix.state_rename in pp.
 eapply (construct _ (rename_parameters f O) I (wr f W) (lr f L) (pr f P) (rename_parameters f J) (pr f S)
  (ArithmeticFusedFutureMapChoice.visible (rn f w) (rn f h)) (rn f h) (rn f tick) (rn f k) (rn f C)
  (rn f t) (rn f B) (rn f d) (rn f D) (rn f u) (rn f V) (rn f a) (rn f IT));
 [exact basis|exact (mv _ within)|exact pp|exact aa].
Defined.

Definition funded G O U W L P J S w credit h tick k C d D u V a IT
 (mo:derives G (conditions O)) (ff:derives G (ArithmeticFusedFutureCompactChoice.funded L W w h))
 (chosen:derives G (ArithmeticFusedFutureObserverChoice.chosen U W P J w (ArithmeticFusedFutureMapChoice.visible w h) credit h))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) w))
 (within:derives G (Le d h)) (prefix:derives G (ArithmeticTypedOffsetPrefix.state P k C d D))
 (amount:derives G (Le a (ArithmeticTypingOffsetParameters.amount P)))
 (old:derives G (ArithmeticRetainedSourceClassifier.at_depth O P k C d u V)):
 derives G (result O S P W (ArithmeticFusedFutureMapChoice.visible w h) tick k d D u V a IT).
Proof.
 eapply (eliminate 2 (normal_bound O));[|exact old];unfold raise;rewrite result_ren,ArithmeticFusedFutureMapChoice.visible_ren.
 match goal with |-derives (?A::_) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (normal_bound O) G A) end.
 pose (f:=fun i=>2+i).
 pose proof (mv _ mo) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ ff) as pp;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in pp.
 pose proof (mv _ chosen) as cc;rewrite ArithmeticFusedFutureBinderActions.obs_ren,ArithmeticFusedFutureMapChoice.visible_ren in cc.
 pose proof (mv _ reserve) as rr;cbn [rename_formula] in rr;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in rr.
 pose proof (mv _ prefix) as pf;rewrite ArithmeticTypedOffsetPrefix.state_rename in pf.
 eapply (funded_head _ (rename_parameters f O) (rename_parameters f U) (wr f W) (lr f L) (pr f P)
 (rename_parameters f J) (pr f S) (rn f w) (rn f credit) (rn f h) (rn f tick) (rn f k) (rn f C)
 (Var 1) (Var 0) (rn f d) (rn f D) (rn f u) (rn f V) (rn f a) (rn f IT));
 [exact mm|exact pp|exact cc|exact rr|exact (mv _ within)|exact pf|exact (mv _ amount)|apply here].
Defined.
Definition remember G O s v a i A u V
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (MO:derives G (conditions (origin s))) (MT:derives G (conditions O))
 (F:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (num:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (origin s) (domain v) i A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (unary TVar a) A u V))
 (head:derives G (lambda u)):
 derives G (ArithmeticFusedCapturedSlotOrigin.origin O (ArithmeticWorkerConstructionSetup.source (worker s)) (source s)
 (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) u V).
Proof.
 pose proof (ArithmeticFusedFutureSourceMemory.complete_variable _ O s v a i A u V MO h st mem num bi lk out head) as old.
 pose proof (and_right _ _ _ (and_left _ _ _ h)) as chosen.
 change (derives G (ArithmeticFusedFutureObserverChoice.chosen (origin s) (worker s) (target s) (interpretation s)
  (width s) (bound s) (price s) (duration s))) in chosen.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))) as joint.
 assert (cap:derives G (result O (source s) (target s) (worker s) (bound s) (tick v)
  (target_depth v) (passed v) (context v) u V (remaining v) (insertion v))).
 { rewrite size in chosen|-*.
   eapply (funded _ O (origin s) (worker s) (maps s) (target s) (interpretation s) (source s)
     (width s) (price s) (duration s) (tick v) (target_depth v) (original_target s) (passed v)
     (context v) u V (remaining v) (insertion v));
   [exact MT|exact F|exact chosen|exact reserve| |field joint| |exact old].
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field h].
   - change (derives G (Le (remaining v) (duration s)));eapply transitive;[apply ArithmeticDigitBounds.extend_left|field h]. }
 eapply (ArithmeticFusedCapturedSlotOrigin.origin_depth G O (K0 (worker s)) (source s)
 (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (Add (target_depth v) (passed v)) (depth v) (context v) u V);[|exact cap].
 apply ArithmeticEquality.symmetry. field joint.
Defined.

Local Abbreviation uv a:=(unary TVar a).
Definition selective O s v t u V:=Imp (Not (lambda t)) (Imp (lambda u)
 (ArithmeticFusedCapturedSlotOrigin.origin O (K0 (worker s)) (source s)
 (ArithmeticFusedCapturedPrefix.target s v) (bound s) (tick v) (depth v) (context v) u V)).
Lemma selective_ren O s v t u V f:rename_formula f (selective O s v t u V)=selective
 (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f t) (rn f u) (rn f V).
Proof. unfold selective,Not;cbn [rename_formula];rewrite !lambda_rename,ArithmeticFusedCapturedSlotOrigin.origin_ren,
 source_ren,ArithmeticFusedCapturedPrefix.target_ren;reflexivity. Qed.

Definition variable G O s v a A u V
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (mo:derives G (conditions (origin s))) (mc:derives G (conditions O))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s))) (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (h:derives G (start s v)) (st:derives G (stored_for true s v)) (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (ty:derives G (typing (origin s) (arity v) (domain v) (uv a) A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (uv a) A u V)):
 derives G (selective O s v (uv a) u V).
Proof.
 eapply (ArithmeticFusedFutureLeaves.read _ true (origin s) (arity v) (domain v) a A);[exact mo|exact ty|].
 intros J f mv i num info.
 pose proof (mv _ mo) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ mc) as cc;rewrite conditions_rename in cc.
 pose proof (mv _ fund) as ff;rewrite ArithmeticFusedFutureCompactChoice.funded_ren in ff.
 pose proof (mv _ reserve) as res;cbn [rename_formula] in res;rewrite ArithmeticOffsetIdentityBudget.reserve_ren in res.
 pose proof (mv _ h) as hh;rewrite start_ren in hh.
 pose proof (mv _ st) as ss;rewrite stored_ren_for in ss.
 pose proof (mv _ mem) as mem';rewrite ArithmeticFusedFutureSourceMemory.memory_ren in mem'.
 pose proof (mv _ out) as oo;rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in oo.
 rewrite selective_ren,ArithmeticArgumentPruning.unary_rename.
 apply imp_intro,imp_intro.
 eapply (remember _ (rename_parameters f O) (move_setup f s)
   (move_frame f v) (rn f a) i (rn f A) (rn f u) (rn f V)).
 - change (rn f (bound s)=ArithmeticFusedFutureMapChoice.visible (rn f (width s)) (rn f (duration s))).
   rewrite size,ArithmeticFusedFutureMapChoice.visible_ren;reflexivity.
 - do 2 apply under;exact mm.
 - do 2 apply under;exact cc.
 - do 2 apply under;exact ff.
 - do 2 apply under;exact res.
 - do 2 apply under;exact hh.
 - do 2 apply under;exact ss.
 - do 2 apply under;exact mem'.
 - do 2 apply under;exact num.
 - do 2 apply under;field info.
 - do 2 apply under;field info.
 - do 2 apply under;exact oo.
 - apply here.
Defined.

End ArithmeticFusedCapturedSlotOriginCapture.
Print Assumptions ArithmeticFusedCapturedSlotOriginCapture.funded.
Print Assumptions ArithmeticFusedCapturedSlotOriginCapture.variable.
