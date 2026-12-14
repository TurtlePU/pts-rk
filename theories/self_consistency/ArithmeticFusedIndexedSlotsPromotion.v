(** An original declaration supplies a compact get/replace pair. Exporting
    that pair and using functionality identifies any higher worker's pair on
    the same environment, even when the higher worker admits larger inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup
 ArithmeticCheckerFacts ArithmeticHereditaryCarrier ArithmeticHereditaryProgram ArithmeticHereditaryFunctionality ArithmeticTypedEnvironmentSyntax
 ArithmeticEnvironmentLookupFunctionality ArithmeticJointEnvironment ArithmeticFusedBinderAssembly ArithmeticFusedIndexedSlots
 ArithmeticFusedResidualVariable ArithmeticFusedFutureGuardedWorld ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedIndexedSlotsPromotion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module P:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation rn:=rename_term. Local Abbreviation up2:=(fun i:nat=>2+i).
Definition models K H:=And (conditions K) (And (conditions H) (And (Le (syntax_bound K) (syntax_bound H)) (Le (worker_bound K) (worker_bound H)))).
Lemma models_ren K H f:rename_formula f (models K H)=models (rename_parameters f K) (rename_parameters f H).
Proof. unfold models;cbn [rename_formula];rewrite !conditions_rename;reflexivity. Qed.
Definition export G K H op xs (m:derives G (models K H))
 (row:derives G (ArithmeticCheckerFacts.fact (worker_table K) (Succ (worker_bound K)) (P.slot op) xs)):
 derives G (ArithmeticCheckerFacts.fact (worker_table H) (Succ (worker_bound H)) (P.slot op) xs).
Proof.
 pose proof (and_left _ _ _ m) as km;pose proof (and_left _ _ _ (and_right _ _ _ m)) as hm.
 pose proof (and_right _ _ _ (and_right _ _ _ m)) as fit.
 exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs (and_right _ _ _ fit) (and_left _ _ _ fit)
  (original_model _ _ km) (original_model _ _ hm) (worker_model _ _ km) (worker_model _ _ hm) row).
Defined.
Definition entry G O K H N L Q seed g k C n D E i A y B (m:derives G (models K H))
 (env:derives G (J.environment O K N L Zero k C n D E)) (slots:derives G (X.slots O K Q seed g k C n D E))
 (bi:derives G (Le (Succ i) k)) (lk:derives G (lookup O C i A)) (gy:derives G (get H E i y))
 (cb:derives G (replaced H Zero n E A B)):derives G (X.result Q seed g n D y B).
Proof.
 pose proof (J.use G O K N L Zero k C n D E i A env bi lk) as found.
 eapply (eliminate 2 L);[|exact found];unfold raise;rewrite X.result_ren.
 match goal with |-derives ?c _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 L G _ : ArithmeticFusedZeroFrameWitnesses.move G c up2) end.
 pose proof (mv _ m) as md;rewrite models_ren in md.
 pose proof (mv _ slots) as ss;rewrite X.slots_ren in ss.
 pose proof (mv _ lk) as ll;rewrite lookup_rename in ll.
 pose proof (mv _ gy) as yy;rewrite get_rename in yy.
 pose proof (mv _ cb) as bb;rewrite replaced_rename in bb.
 match goal with |-derives (?cl::?ctx) _=>pose proof (here ctx cl) as pair end.
 pose proof (and_left _ _ _ pair) as low_y;pose proof (and_left _ _ _ (and_right _ _ _ pair)) as low_b.
 pose proof (and_left _ _ _ (and_right _ _ _ md)) as hm.
 pose proof (export _ _ _ P.EnvGet [up 2 E;up 2 i;Var 1] md low_y) as high_y.
 pose proof (export _ _ _ P.Replace [Zero;up 2 n;up 2 E;up 2 A;Var 0] md low_b) as high_b.
 eapply (ArithmeticFusedResidualVariable.move_root _ (W.up0 2 Q) (up 2 seed) (up 2 g) (up 2 n) (up 2 D) (Var 1) (Var 0));
 [apply eq_reflexivity|exact (ArithmeticEnvironmentLookupFunctionality.lookup_unique _ _ _ _ _ _ _ _ _ (worker_model _ _ hm) high_y yy)|
 exact (ArithmeticHereditaryFunctionality.replace_unique _ _ _ _ _ _ _ _ (ArithmeticFusedBinderAssembly.functional _ _ hm) high_b bb)|
 eapply X.use;[exact ss|exact (mv _ bi)|exact ll|exact low_y|exact low_b]].
Defined.
Definition promote G O K H N L Q seed g k C n D E (m:derives G (models K H))
 (env:derives G (J.environment O K N L Zero k C n D E)) (slots:derives G (X.slots O K Q seed g k C n D E)):
 derives G (X.slots O H Q seed g k C n D E).
Proof.
 apply X.introduce;intros U f mv i A y B bi lk gy cb.
 pose proof (mv _ m) as md;rewrite models_ren in md.
 pose proof (mv _ env) as en;rewrite J.environment_rename in en.
 pose proof (mv _ slots) as ss;rewrite X.slots_ren in ss.
 eapply entry;[exact md|exact en|exact ss|exact bi|exact lk|exact gy|exact cb].
Defined.
End ArithmeticFusedIndexedSlotsPromotion.
Print Assumptions ArithmeticFusedIndexedSlotsPromotion.promote.
