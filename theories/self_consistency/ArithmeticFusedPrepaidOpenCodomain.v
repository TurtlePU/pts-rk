(** Read the original open formation premise under its matched source and
    destination declarations, using the actual rank-zero product replay. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticFactTransport ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryFunctionality ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticFusedBinderAssembly ArithmeticFusedSpineBinder ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameInduction ArithmeticFusedZeroTotality ArithmeticFusedZeroPrefixReady
 ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameOpening ArithmeticFusedZeroTypedApplication
 ArithmeticFusedZeroSortedResult ArithmeticFusedZeroHead ArithmeticLiftedEnvironmentSyntax ArithmeticFusedFutureFrameEntries
 ArithmeticWorkerConstructionSetup ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedActivation
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypedModelSyntax ArithmeticFusedReentryCarrier
 ArithmeticFusedCapturedIndexCall ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroModelChoice
 ArithmeticTypedDestinationCarriers ArithmeticHereditaryProgram ArithmeticFusedClosureEnvironment
 ArithmeticFusedPrepaidHiddenDomain ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticTypingRowDescent.
Module ArithmeticFusedPrepaidOpenCodomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module P:=ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Module S0:=ArithmeticFusedZeroSortedResult.ArithmeticFusedZeroSortedResult.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation result:=F.result.
Local Abbreviation open_sort F n D X Z b:=(S0.sorted (F.destination F) (Succ n) (ext D X) Z b).
Local Ltac carry mv h := let t:=fresh "moved" in pose proof (mv _ h) as t;
 repeat first[rewrite ArithmeticFusedZeroFrameActions.spec_ren in t|
 rewrite ArithmeticFusedZeroFrameActions.state_ren in t|rewrite typing_rename in t|
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename in t|rewrite replaced_rename in t|rewrite ArithmeticArgumentPruning.unary_rename in t|
 rewrite ArithmeticBinaryConstructors.binary_rename in t|rewrite M.data_rename in t|rewrite ArithmeticCheckerFacts.fact_rename in t|
 progress cbn [rename_formula rename_term map] in t];exact t.
Definition codomain G F0 k C n D E A B b X Z X0
 (same:F.classes F0=F.destination F0) (ready:M.ready G F0)
 (budget:derives G (Le (ArithmeticFusedZeroFrameBounds.data F0) (F.box F0)))
 (nf:derives G (norm (F.terminal F0) (Succ k) B))
 (body:derives G (F.spec F0 (Succ k) (ext C A) B (sort b)))
 (rp:derives G (replaced (F.terminal F0) Zero n E (pi A B) (pi X Z)))
 (open0:derives G (L.lifted F0 k C A n D E X0)):
 derives G (open_sort F0 n D X0 Z b).
Proof.
 eapply (V.frame G F0 k C A n D E X0);[exact open0|].
 intros J f mv z bounds opened;rewrite S0.sorted_ren,ArithmeticBinaryConstructors.binary_rename.
 pose (F':=F.rename_family f F0).
 pose proof (V.ready_at _ _ _ mv _ ready) as ready1;pose proof (ready1 M.terminal_model) as mt.
 pose proof (ArithmeticFusedSpineBinder.children J (F.terminal F') false Zero (rn f n) (rn f E) (z 12)
   (rn f A) (rn f B) (rn f X) (rn f Z) mt (and_right _ _ _ opened) ltac:(carry mv rp)) as children.
 pose proof (L.under J F' z (rn f k) (rn f C) (rn f A) (rn f n) (rn f D) (rn f E) (rn f X0)
  (rn f B) (sort (rn f b)) bounds opened ltac:(carry mv budget) ltac:(carry mv nf) ltac:(carry mv body)) as output.
 unfold F.result in output. change (F.classes F') with (rename_parameters f (F.classes F0)) in output;rewrite same in output.
 exact (S0.classifier J (F.destination F') (F.terminal F') (F.width F') (Succ (rn f k)) (ext (rn f C) (rn f A))
 (Succ (rn f n)) (ext (rn f D) (rn f X0)) (ArithmeticLiftedEnvironmentSyntax.lifted (z 12)) (rn f B) (rn f b)
 (rn f Z) mt (and_right _ _ _ children) output).
Defined.
Definition at_frame G F0 (v:nat->term) k C f u A B a av b X Z
 (same:F.classes F0=F.destination F0) (ready:M.ready G F0) (provide:P.provider G F0)
 (budget:derives G (Le (ArithmeticFusedZeroFrameBounds.data F0) (F.box F0)))
 (parent:derives G (F.state F0 v k C))
 (fun0:derives G (typing (F.origin F0) k C f (pi A B)))
 (arg:derives G (typing (F.origin F0) k C u A))
 (domain:derives G (typing (F.origin F0) k C A (sort a)))
 (range0:derives G (typing (F.origin F0) (Succ k) (ext C A) B (sort b)))
 (grade:derives G (ArithmeticFusedZeroTypedApplication.grade (F.origin F0) a av))
 (dom:derives G (result F0 k C A (sort a) (v 12) (v 13) (v 14)))
 (rp:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi A B) (pi X Z))):
 derives G (open_sort F0 (v 12) (v 13) X Z b).
Proof.
 pose proof (ArithmeticFusedZeroStructuralInputs.normal_classifier G F0 u k C A ready arg) as na.
 pose proof (ArithmeticFusedZeroStructuralInputs.normal_classifier G F0 f k C _ ready fun0) as np.
 pose proof (ArithmeticFusedZeroHead.second G (F.terminal F0) ArithmeticBinaryConstructors.PiNode k A B (ready M.terminal_model) np) as nb.
 pose proof (ArithmeticFusedZeroFrameInduction.at_typing G F0 (Succ k) (ext C A) B (sort b)
   ready (ArithmeticFusedZeroTotality.gate G F0 ready provide budget) range0) as spec.
 eapply (V.pair G F0 v k C A (sort a));[exact dom|].
 intros J i mv x ax decl;rewrite S0.sorted_ren,ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticArgumentPruning.unary_rename in decl.
 pose (F':=F.rename_family i F0);pose (v':=fun j=>rn i (v j)).
 pose proof (V.ready_at _ _ _ mv _ ready) as mr.
 assert (gr:derives J (ArithmeticFusedZeroTypedApplication.grade (F.origin F') (rn i a) (rn i av))).
 { unfold ArithmeticFusedZeroTypedApplication.grade in *;carry mv grade. }
 pose proof (provide J i mv v' (rn i k) (rn i C) (rn i A) x ax (rn i a) (rn i av)
  (ext (rn i C) (rn i A)) (rn i B) (sort (rn i b))
  ltac:(carry mv parent) ltac:(carry mv domain) ltac:(carry mv range0) ltac:(carry mv na) gr decl) as opened.
 assert (prod:derives J (replaced (F.terminal F') Zero (v' 12) (v' 14) (pi (rn i A) (rn i B)) (pi (rn i X) (rn i Z))))
   by (carry mv rp).
 assert (ident:F.classes F'=F.destination F') by (change (rename_parameters i (F.classes F0)=rename_parameters i (F.destination F0));rewrite same;reflexivity).
 pose proof (codomain J F' (rn i k) (rn i C) (v' 12) (v' 13) (v' 14) (rn i A) (rn i B) (rn i b)
    (rn i X) (rn i Z) x ident mr ltac:(carry mv budget) ltac:(carry mv nb) ltac:(carry mv spec) prod opened) as got.
 pose proof (ArithmeticFusedSpineBinder.annotation J (F.terminal F') false Zero (v' 12) (v' 14) (rn i A) (rn i B)
   (rn i X) (rn i Z) (mr M.terminal_model) prod) as left.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique J (ArithmeticFusedBinderAssembly.worker (F.terminal F'))
    Zero (v' 12) (v' 14) (rn i A) x (rn i X) (ArithmeticFusedBinderAssembly.functional _ _ (mr M.terminal_model))
    (and_left _ _ _ decl) left) as eq.
 apply and_intro;[|exact (and_right _ _ _ got)].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ got)].
 split;[apply eq_reflexivity|split;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact eq]|
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C0:=ArithmeticFusedCapturedPrefix.ArithmeticFusedCapturedPrefix.
Module I:=ArithmeticFusedCapturedIndexCall.ArithmeticFusedCapturedIndexCall.
Module T:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module Z0:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (E.worker s)).
Local Abbreviation grade:=ArithmeticFusedZeroTypedApplication.grade.
Definition inputs O PS s v q k C env f u A B a av b X Z:=And
 (I.inputs true u O PS s v q k C env A (sort a))
 (And (typing O k C f (pi A B)) (And (typing O (Succ k) (ext C A) B (sort b))
 (And (grade O a av) (replaced (K s) Zero (E.depth v) env (pi A B) (pi X Z))))).
Lemma inputs_ren O PS s v q k C env f u A B a av b X Z g:rename_formula g (inputs O PS s v q k C env f u A B a av b X Z)=
 inputs (rename_parameters g O) (T.rename_parameters g PS) (E.move_setup g s) (E.move_frame g v)
 (rn g q) (rn g k) (rn g C) (rn g env) (rn g f) (rn g u) (rn g A) (rn g B) (rn g a) (rn g av) (rn g b) (rn g X) (rn g Z).
Proof. unfold inputs,grade;cbn [rename_formula];rewrite I.inputs_ren,!typing_rename,ArithmeticCheckerFacts.fact_rename,replaced_rename,
 !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition output s v X Z b:=S0.sorted (E.interpretation s) (Succ (E.depth v)) (ext (E.context v) X) Z b.
Lemma output_ren s v X Z b g:rename_formula g (output s v X Z b)=output (E.move_setup g s) (E.move_frame g v) (rn g X) (rn g Z) (rn g b).
Proof. unfold output;rewrite S0.sorted_ren,ArithmeticBinaryConstructors.binary_rename,E.interp_ren;reflexivity. Qed.
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition at_models G O PS s v q k C env f u A B a av b X Z Rs Ns p Rt Nt Wt It
 (in0:derives G (inputs O PS s v q k C env f u A B a av b X Z))
 (src:derives G (ArithmeticTypingOffsetSetup.conditions (C0.source O s v Rs Ns p)))
 (target:derives G (ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal (Z0.carrier s)) Rt Nt Wt It)):
 derives G (output s v X Z b).
Proof.
 pose proof (and_left _ _ _ in0) as call. pose proof (and_right _ _ _ call) as data0.
 pose (frame:=C0.phase O s v k C Rs Ns p Rt Nt Wt It).
 pose (v0:=C0.fields s v C env).
 assert (ready:M.ready G frame) by (eapply (C0.ready G O s v k C);first[exact src|exact target|field data0]).
 assert (provider:P.provider G frame) by (eapply (C0.provider G O s v k C A (sort a));first[exact src|exact target|field data0]).
 pose proof (C0.initialize_index G O s v k C A (sort a)
 ltac:(field data0) ltac:(field data0) ltac:(field data0) ltac:(field data0) ltac:(field data0)
 ltac:(field data0) ltac:(field data0) ltac:(field data0) ltac:(field data0)
 Rs Ns p src Rt Nt Wt It target PS env q ltac:(field call) ltac:(field data0) ltac:(field data0)) as state.
 assert (nf:derives G (norm (F.terminal frame) k A)) by
   (eapply (ArithmeticFusedZeroPrefixReady.classifier_normal G frame k C u A);[exact ready|field data0]).
 pose proof (C0.run_normal_index G O s v k C A (sort a)
 ltac:(field data0) ltac:(field data0) ltac:(field data0) ltac:(field data0) ltac:(field data0)
 ltac:(field data0) ltac:(field data0) ltac:(field data0) ltac:(field data0)
 Rs Ns p src Rt Nt Wt It target PS env q ltac:(field call) ltac:(field data0) ltac:(field data0) nf) as dom.
 assert (srcmodel:derives G (conditions (K s))) by (eapply Z0.worker_conditions;field data0).
 pose proof (M.terminal_cover G frame v0 k C ready state) as cover.
 assert (rp:derives G (replaced (F.terminal frame) Zero (v0 12) (v0 14) (pi A B) (pi X Z))).
 { eapply (ArithmeticTypedDestinationCarriers.worker G (K s) (F.terminal frame) ArithmeticHereditaryProgram.Replace);
   [exact srcmodel|exact (ready M.terminal_model)|field cover|field cover|field in0]. }
 eapply (at_frame G frame v0 k C f u A B a av b X Z);[reflexivity|exact ready|exact provider| |
 exact state|field in0|field data0|field data0|field in0|field in0|exact dom|exact rp].
 unfold frame,C0.phase,ArithmeticFusedZeroPrefixReady.family;cbn [F.box F.logarithm F.depth].
 unfold C0.box;ArithmeticFusedZeroSelection.pick.
Defined.
Definition at_prefix G O PS s v q k C env f u A B a av b X Z Rs Ns p
 (in0:derives G (inputs O PS s v q k C env f u A B a av b X Z))
 (src:derives G (ArithmeticTypingOffsetSetup.conditions (C0.source O s v Rs Ns p))):
 derives G (output s v X Z b).
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (ArithmeticFusedReentryCarrier.terminal (Z0.carrier s)) (output s v X Z b)).
 intros J g mv Rt Nt Wt It target bound;rewrite output_ren.
 pose proof (mv _ in0) as h;rewrite inputs_ren in h.
 pose proof (mv _ src) as ss;rewrite ArithmeticTypingOffsetSetup.conditions_rename,C0.source_ren in ss.
 rewrite ArithmeticFusedReentryCarrier.terminal_ren,Z0.carrier_ren in target.
 eapply at_models;[exact h|exact ss|exact target].
Defined.
Definition physical G O PS s v q k C env f u A B a av b X Z
 (in0:derives G (inputs O PS s v q k C env f u A B a av b X Z)):derives G (output s v X Z b).
Proof.
 apply (ArithmeticFusedZeroModelChoice.offset G (ArithmeticFusedZeroSelection.old O) (normal_bound O)
   (Z0.helpers O s v) (Z0.data O s v) (output s v X Z b)).
 intros J g mv Rs Ns p src;rewrite output_ren.
 pose proof (mv _ in0) as h;rewrite inputs_ren in h.
 rewrite ArithmeticFusedZeroSelectionActions.old_ren,Z0.helpers_ren,Z0.data_ren in src.
 eapply at_prefix;[exact h|exact src].
Defined.
Module D0:=ArithmeticFusedPrepaidHiddenDomain.ArithmeticFusedPrepaidHiddenDomain.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Local Abbreviation app:=ArithmeticNormalizedProgram.typing_application.
Local Abbreviation ty:=(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing).
Definition descent G O PS s v q env Lt j T node X Z
 (h:ArithmeticFusedCapturedActivation.requirements G (up_parameters 15 O) s v)
 (credit:derives G (Le q (E.bound s)))
 (aligned:derives G (ArithmeticFusedClosureEnvironment.state_index_at (up_parameters 15 O) PS (C0.target s v) (K s) (E.bound s)
    q (Var 0) (Var 1) (E.depth v) (E.context v) env))
 (stage:derives G (R.state (up_parameters 15 O) j T (up 15 Lt)))
 (matrix:derives G (ArithmeticRelativeHornActions.matrix app (syntax_table O) (Succ (syntax_bound O)) Lt (R.carrier O) node))
 (product:derives G (replaced (K s) Zero (E.depth v) env (pi (Var 4) (Var 5)) (pi X Z))):
 derives G (output s v X Z (Var 11)).
Proof.
 pose (get:=D0.original_premise G O Lt j T node (ArithmeticFusedCapturedActivation.original h) stage matrix).
 eapply (physical G (up_parameters 15 O) PS s v q (Var 0) (Var 1) env (Var 2) (Var 3) (Var 4) (Var 5)
  (Var 9) (Var 10) (Var 11) X Z);apply and_intro.
 - eapply D0.prepare;[exact h|exact credit|exact aligned| |].
   + exact (get 1 ty [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl).
   + exact (get 3 ty [Var 0;Var 1;Var 4;sort (Var 9)] ltac:(cbn;lia) eq_refl).
 - apply and_intro;[exact (get 0 ty [Var 0;Var 1;Var 2;pi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl)|].
   apply and_intro;[exact (get 4 ty [Succ (Var 0);ext (Var 1) (Var 4);Var 5;sort (Var 11)] ltac:(cbn;lia) eq_refl)|].
   apply and_intro;[|exact product].
   exact (ArithmeticRelativeHornArguments.external_premise G app (syntax_table O) (Succ (syntax_bound O)) Lt
     (R.carrier O) node 0 Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl matrix).
Defined.
End ArithmeticFusedPrepaidOpenCodomain.
Print Assumptions ArithmeticFusedPrepaidOpenCodomain.physical.
Print Assumptions ArithmeticFusedPrepaidOpenCodomain.descent.
