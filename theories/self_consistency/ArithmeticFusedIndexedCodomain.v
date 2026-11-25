(** Open a retained physical binder and recover its original-context
    joint interpretation on the same compact shifted list and domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram
 ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax ArithmeticTypedVariable
 ArithmeticTypedLiftModelActions ArithmeticJointEnvironment ArithmeticFusedSpineImages ArithmeticFusedMixedTelescope ArithmeticFusedZeroReentry
 ArithmeticFusedIndexedFormation ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroTypedApplication
 ArithmeticFusedSpineBinder ArithmeticFusedBinderAssembly ArithmeticHereditaryFunctionality ArithmeticEnvironmentShiftFunctionality
 ArithmeticTypedDestinationCarriers ArithmeticHereditaryFunctionBinder.
Module ArithmeticFusedIndexedCodomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module P:=ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module Z:=ArithmeticFusedIndexedFormation.ArithmeticFusedIndexedFormation.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation shift:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation joint O K D k C n E Y:=(J.environment O K D (worker_bound K) Zero k C n E Y).
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition basis O K S b n k C E:=And (Z.support O K S b n k C E)
 (And (scoped K n k E) (ArithmeticHereditaryNormalSyntax.environment K n E)).
Lemma basis_ren O K S b n k C E f:rename_formula f (basis O K S b n k C E)=
 basis (rename_parameters f O) (rename_parameters f K) (rename_parameters f S)
 (rn f b) (rn f n) (rn f k) (rn f C) (rn f E).
Proof. unfold basis;cbn [rename_formula];rewrite Z.support_ren,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Lemma basis_sub O K S b n k C E f:subst_formula f (basis O K S b n k C E)=
 basis (subst_parameters f O) (subst_parameters f K) (subst_parameters f S)
 (subst_term f b) (subst_term f n) (subst_term f k) (subst_term f C) (subst_term f E).
Proof. unfold basis,Z.support;cbn [subst_formula];rewrite ArithmeticTypedLiftModelActions.normal_conditions_subst,ArithmeticFusedZeroFrameActions.reserve_sub,
 ArithmeticFusedMixedTelescope.lookup_scopes_sub,ArithmeticFusedSpineImages.images_sub,scoped_subst,
 ArithmeticHereditaryNormalSyntax.environment_subst;reflexivity. Qed.
Definition basis_at G O K S b n k C E Y (eq:derives G (Eq E Y)) (h:derives G (basis O K S b n k C E)):
 derives G (basis O K S b n k C Y).
Proof.
 pose proof (eq_subst G E Y (basis (up_parameters 1 O) (up_parameters 1 K) (up_parameters 1 S)
   (shift_term b) (shift_term n) (shift_term k) (shift_term C) (Var 0))) as sub.
 unfold inst,up_parameters in sub;change (fun i=>1+i) with Datatypes.S in sub;
 rewrite !basis_sub,!parameters_inst,!instantiate_shift_term in sub;exact (sub eq h).
Defined.
Definition env_at G O K N n k C D E Y (eq:derives G (Eq E Y)) (h:derives G (joint O K N k C n D E)):
 derives G (joint O K N k C n D Y).
Proof.
 pose proof (eq_subst G E Y (J.environment (up_parameters 1 O) (up_parameters 1 K) (up_parameters 1 N)
  (shift_term (worker_bound K)) Zero (shift_term k) (shift_term C) (shift_term n) (shift_term D) (Var 0))) as sub.
 unfold inst,up_parameters in sub;change (fun i=>1+i) with Datatypes.S in sub;
 rewrite !J.environment_subst,!parameters_inst,!instantiate_shift_term in sub;exact (sub eq h).
Defined.
Definition context_at G O K N n k C D X E (eq:derives G (Eq D X)) (h:derives G (joint O K N k C n D E)):
 derives G (joint O K N k C n X E).
Proof.
 pose proof (eq_subst G D X (J.environment (up_parameters 1 O) (up_parameters 1 K) (up_parameters 1 N)
  (shift_term (worker_bound K)) Zero (shift_term k) (shift_term C) (shift_term n) (Var 0) (shift_term E))) as sub.
 unfold inst,up_parameters in sub;change (fun i=>1+i) with Datatypes.S in sub;
 rewrite !J.environment_subst,!parameters_inst,!instantiate_shift_term in sub;exact (sub eq h).
Defined.
Definition opened G F0 K b k C A n D E X Y (ready:M.ready G F0)
 (compact:derives G (basis (F.origin F0) K (F.terminal F0) b (Succ n) (Succ k) (ext C A) (lift Y)))
 (sh:derives G (shift K E Y))
 (frame:derives G (L.lifted F0 k C A n D E X)):
 derives G (joint (F.origin F0) K (F.destination F0) (Succ k) (ext C A) (Succ n) (ext D X) (lift Y)).
Proof.
 eapply (V.frame G F0 k C A n D E X);[exact frame|].
 intros H f mv z bounds op;rewrite J.environment_rename,!ArithmeticBinaryConstructors.binary_rename.
 pose (F':=F.rename_family f F0). pose (K':=rename_parameters f K).
 pose proof (V.ready_at _ _ _ mv F0 ready) as rr. pose proof (rr M.terminal_model) as mt.
 pose proof (mv _ compact) as ss;rewrite basis_ren,ArithmeticBinaryConstructors.binary_rename in ss.
 pose proof (and_left _ _ _ ss) as support.
 assert (same:derives H (Eq (z 12) (rn f Y))).
 { eapply ArithmeticEnvironmentShiftFunctionality.shift_unique;[exact (original_model _ _ mt)|exact (worker_model _ _ mt)|eapply and_right;exact op|].
   pose proof (mv _ sh) as sh';rewrite ArithmeticSupportedLiftResult.shifted_rename in sh'.
   eapply (ArithmeticTypedDestinationCarriers.worker H K' (F.terminal F') ArithmeticHereditaryProgram.EnvShift);
   [field support|exact mt|field support|field support|exact sh']. }
 assert (es:derives H (Eq (lift (z 12)) (lift (rn f Y)))) by (apply ArithmeticBinaryConstructors.binary_equal;[exact same|apply eq_reflexivity]).
 pose proof (basis_at H _ K' _ (rn f b) (Succ (rn f n)) (Succ (rn f k)) (ext (rn f C) (rn f A))
   (lift (rn f Y)) (lift (z 12)) (symmetry _ _ _ es) ss) as child.
 eapply (env_at H (F.origin F') K' (F.destination F') (Succ (rn f n)) (Succ (rn f k))
   (ext (rn f C) (rn f A)) (ext (rn f D) (rn f X)) (lift (z 12)) (lift (rn f Y)));[exact es|].
 eapply (Z.environment H F' (L.child z (rn f n) (rn f D) (rn f X)) K' (rn f b)
   (Succ (rn f k)) (ext (rn f C) (rn f A)));[exact rr|field child|eapply and_left;exact op|field (and_right _ _ _ child)|field (and_right _ _ _ child)].
Defined.
Definition at_frame G F0 (v:nat->term) K b k C A B t T a av X Z0 Y lam
 (ready:M.ready G F0) (provide:P.provider G F0)
 (parent:derives G (F.state F0 v k C)) (domain:derives G (typing (F.origin F0) k C A (sort a)))
 (body:derives G (typing (F.origin F0) (Succ k) (ext C A) t T))
 (normal:derives G (norm (F.terminal F0) k A))
 (grade:derives G (ArithmeticFusedZeroTypedApplication.grade (F.origin F0) a av))
 (data:derives G (F.result F0 k C A (sort a) (v 12) (v 13) (v 14)))
 (compact:derives G (basis (F.origin F0) K (F.terminal F0) b (Succ (v 12)) (Succ k) (ext C A) (lift Y)))
 (sh:derives G (shift K (v 14) Y))
 (rp:derives G (replaced K Zero (v 12) (v 14) (binary (ArithmeticHereditaryFunctionBinder.binder_tag lam) A B)
    (binary (ArithmeticHereditaryFunctionBinder.binder_tag lam) X Z0))):
 derives G (joint (F.origin F0) K (F.destination F0) (Succ k) (ext C A) (Succ (v 12)) (ext (v 13) X) (lift Y)).
Proof.
 pose proof (and_left _ _ _ compact) as sup.
 pose proof (ArithmeticFusedSpineBinder.annotation G K lam Zero (v 12) (v 14) A B X Z0 ltac:(field sup) rp) as rk.
 assert (rt:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) A X)) by
  (eapply (ArithmeticTypedDestinationCarriers.worker G K (F.terminal F0) ArithmeticHereditaryProgram.Replace);
    [field sup|exact (ready M.terminal_model)|field sup|field sup|exact rk]).
 eapply (V.pair G F0 v k C A (sort a));[exact data|]. intros H f mv x ax decl.
 rewrite J.environment_rename,!ArithmeticBinaryConstructors.binary_rename.
 pose (F':=F.rename_family f F0). pose (v':=fun j=>rn f (v j)).
 pose proof (V.ready_at _ _ _ mv F0 ready) as rr.
 pose proof (mv _ parent) as pp;rewrite ArithmeticFusedZeroFrameActions.state_ren in pp.
 pose proof (mv _ domain) as dd;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in dd.
 pose proof (mv _ body) as bb;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in bb.
 pose proof (mv _ normal) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof (mv _ grade) as gg;unfold ArithmeticFusedZeroTypedApplication.grade in gg;rewrite ArithmeticCheckerFacts.fact_rename in gg.
 rewrite ArithmeticArgumentPruning.unary_rename in decl.
 pose proof (provide H f mv v' (rn f k) (rn f C) (rn f A) x ax (rn f a) (rn f av)
   (ext (rn f C) (rn f A)) (rn f t) (rn f T) pp dd bb nn gg decl) as opened0.
 pose proof (mv _ rt) as rt';rewrite replaced_rename in rt'.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique H (ArithmeticFusedBinderAssembly.worker (F.terminal F'))
   Zero (v' 12) (v' 14) (rn f A) x (rn f X) (ArithmeticFusedBinderAssembly.functional _ _ (rr M.terminal_model))
   (and_left _ _ _ decl) rt') as eq.
 pose proof (mv _ compact) as cc;rewrite basis_ren,ArithmeticBinaryConstructors.binary_rename in cc.
 pose proof (mv _ sh) as yy;rewrite ArithmeticSupportedLiftResult.shifted_rename in yy.
 eapply (context_at H (F.origin F') (rename_parameters f K) (F.destination F') (Succ (v' 12))
  (Succ (rn f k)) (ext (rn f C) (rn f A)) (ext (v' 13) x) (ext (v' 13) (rn f X)) (lift (rn f Y)));
 [apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact eq]|].
 eapply (opened H F' (rename_parameters f K) (rn f b) (rn f k) (rn f C) (rn f A)
  (v' 12) (v' 13) (v' 14) x (rn f Y));[exact rr|exact cc|exact yy|exact opened0].
Defined.
End ArithmeticFusedIndexedCodomain.
Print Assumptions ArithmeticFusedIndexedCodomain.at_frame.
