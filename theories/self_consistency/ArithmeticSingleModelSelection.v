(** Open the existing finite model construction for a single substitution.
    The eight bounded blocks are the very models checked by its builder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticInductionSyntax
 ArithmeticHereditaryNormalSetup ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseRenaming ArithmeticTypedLiftModelLimits ArithmeticTypedLiftModelActions ArithmeticTypedLiftModelSyntax ArithmeticTypedLiftSetup
 ArithmeticTypedSingleSetup ArithmeticTypedSingleModelLimits ArithmeticTypedSingleModelSyntax ArithmeticTypedSingleModels ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSingleModelSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation ext:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation inst:=ArithmeticTypedLiftModelLimits.instance.
Local Abbreviation pkg:=ArithmeticTypedLiftModelSyntax.package.
Local Abbreviation target:=ArithmeticTypedSingleModelLimits.template.
Lemma model_comp f g P:rename_parameters f (rename_parameters g P)=rename_parameters (fun j=>f(g j)) P.
Proof. unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply rename_term_comp. Qed.
Definition compose G K J f g (m:ext G K f)(b:ext K J g):ext G J (fun i=>g(f i)).
Proof. intros X h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply b,m,h. Defined.
Local Abbreviation fam:=ArithmeticTypedLiftModelSyntax.point.
Definition accepts G P Q X:=forall J f a,ext G J f->
 derives J (ArithmeticTypedLiftSetup.conditions (inst (rename_parameters f P)(rename_parameters f Q) a))->derives J (rename_formula f X).
Definition moved G J f P Q X (m:ext G J f)(step:accepts G P Q X):accepts J (rename_parameters f P)(rename_parameters f Q)(rename_formula f X).
Proof. intros K g a mv ok;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !model_comp in ok.
 exact (step K (fun i=>g(f i)) a (compose _ _ _ _ _ m mv) ok). Qed.
Lemma same_model P:rename_parameters (fun i=>i) P=P.
Proof. unfold rename_parameters;destruct P;unfold map_parameters;f_equal;apply ArithmeticClauseRenaming.term_identity. Qed.
Definition finish G P Q a X (M:derives G (ArithmeticTypedLiftSetup.conditions (inst P Q a)))(step:accepts G P Q X):derives G X.
Proof. assert (m:ext G G (fun i=>i)) by (intros Z h;rewrite ArithmeticInductionSyntax.rename_identity;exact h).
 specialize (step G (fun i=>i) a m);rewrite !same_model,ArithmeticInductionSyntax.rename_identity in step;apply step;exact M. Qed.
Local Ltac next_block n next M step:=
 eapply (eliminate n);[|exact M];unfold raise;
 eapply next;[apply here|eapply moved;[apply ArithmeticFusedZeroFrameWitnesses.raised|exact step]].
Definition stage7 G P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_7 P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48))(step:accepts G P Q X):derives G X.
Proof. next_block 4 finish M step. Qed.
Definition stage6 G P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_6 P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44))(step:accepts G P Q X):derives G X.
Proof. next_block 4 stage7 M step. Qed.
Definition stage5 G P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_5 P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35))(step:accepts G P Q X):derives G X.
Proof. next_block 9 stage6 M step. Qed.
Definition stage4 G P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_4 P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33))(step:accepts G P Q X):derives G X.
Proof. next_block 2 stage5 M step. Qed.
Definition stage3 G P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_3 P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14))(step:accepts G P Q X):derives G X.
Proof. next_block 19 stage4 M step. Qed.
Definition stage2 G P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_2 P Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))(step:accepts G P Q X):derives G X.
Proof. next_block 4 stage3 M step. Qed.
Definition stage1 G P Q x0 x1 X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_1 P Q x0 x1))(step:accepts G P Q X):derives G X.
Proof. next_block 9 stage2 M step. Qed.
Definition lift_models G P Q  X (M:derives G (ArithmeticTypedLiftModelSyntax.stage_0 P Q ))(step:accepts G P Q X):derives G X.
Proof. next_block 2 stage1 M step. Qed.
Theorem choose_at G P X (M:derives G (conditions P))
 (use:forall J f R V IR IV IT IU IA a,ext G J f->
 derives J (ArithmeticTypedSingleSetup.conditions (ArithmeticTypedSingleModelLimits.instance (rename_parameters f P) R V IR IV IT IU IA a))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticTypedSingleModels.construct G P M) as pack.
 eapply (lift_models G P (target P) X (and_right _ _ _ pack));intros J f a mv ms.
 pose proof (mv _ (and_left _ _ _ pack)) as aux;rewrite ArithmeticTypedSingleModelSyntax.auxiliary_rename in aux.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 7);[|exact aux];unfold raise.
 match goal with |-derives (?A::context 7 ?V _) _=>pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 7 V J A);pose proof (here (context 7 V J) A) as pt end.
 pose proof (m _ ms) as lift;rewrite ArithmeticTypedLiftSetup.conditions_rename,ArithmeticTypedLiftModelActions.instance_rename in lift.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (g:=fun i=>7+i).
 pose (H:=ArithmeticTypedSingleModelLimits.instance (up_parameters 7 (rename_parameters f P))(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(fun i=>rename_term g (a i))).
 eapply (use _ (fun i=>g(f i)) (Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(fun i=>rename_term g (a i)) (compose _ _ _ _ _ mv m)).
 rewrite <- (model_comp g f P).
 apply ArithmeticTypedSingleModelSyntax.ready;[exact pt|].
 unfold up_parameters;rewrite <-ArithmeticTypedSingleModelLimits.template_rename,<-ArithmeticTypedSingleModelLimits.template_rename;exact lift.
Qed.
Theorem choose G P X (M:derives G (conditions P))
 (use:forall J f H,ext G J f->ArithmeticTypedSingleSetup.source H=rename_parameters f P->
 derives J (ArithmeticTypedSingleSetup.conditions H)->derives J (rename_formula f X)):derives G X.
Proof. eapply choose_at;[exact M|];intros J f R V IR IV IT IU IA a mv h;eapply (use J f (ArithmeticTypedSingleModelLimits.instance (rename_parameters f P) R V IR IV IT IU IA a));[exact mv|reflexivity|exact h]. Qed.
End ArithmeticSingleModelSelection.
Print Assumptions ArithmeticSingleModelSelection.choose_at.
Print Assumptions ArithmeticSingleModelSelection.choose.
