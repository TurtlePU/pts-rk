(** The local application step of the singleton/pass correspondence. Once
    the two operands agree, the original greedy effect fixes the worker value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticNormalizedProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryFunctionality ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroHead ArithmeticFusedZeroApplication ArithmeticTypedSourceTransfer ArithmeticTypedDestinationCarriers ArithmeticFusedBinderAssembly
 ArithmeticTypedModelSyntax ArithmeticFusedZeroModelChoice ArithmeticFusedZeroSelection ArithmeticFusedOuterPassBeta ArithmeticFactTransport
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterPassEffect.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation NF:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation one:=(Succ Zero). Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation applied K r n f u v:=(ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) ArithmeticHereditaryProgram.Apply [r;n;f;u;v]).
Definition budget K r n f u:=sum [syntax_bound K;normal_bound K;worker_bound K;ArithmeticFusedZeroHead.application_head K r n f u].
Lemma budget_ren K r n f u h:rn h (budget K r n f u)=budget (rename_parameters h K) (rn h r) (rn h n) (rn h f) (rn h u).
Proof. unfold budget,sum,ArithmeticFusedZeroHead.application_head;cbn [fold_right rename_term];unfold ArithmeticHereditaryProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;
 cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition neutral G K r n f u v (mk:derives G (conditions K)) (nf:derives G (NF K n f)) (nl:derives G (Not (lambda f)))
 (row:derives G (applied K r n f u v)):derives G (Eq v (app f u)).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (budget K r n f u));intros J h move R N T A chosen sizes.
 rewrite budget_ren in chosen. pose (K1:=rename_parameters h K). pose (w:=budget K1 (rn h r) (rn h n) (rn h f) (rn h u)).
 pose (L:=ArithmeticTypedModelSyntax.instance w R N T A). pose (ml:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ chosen).
 pose proof (move _ mk) as m;rewrite conditions_rename in m. pose proof (move _ nf) as n0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in n0.
 pose proof (move _ nl) as no;unfold Not in no;cbn [rename_formula] in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no.
 pose proof (move _ row) as rr;rewrite ArithmeticHereditaryFacts.fact_rename in rr;cbn [map] in rr.
 assert (inc:derives J (ArithmeticTypedSourceTransfer.includes K1 L)).
 { apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ m)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ ml)|apply and_intro]].
   all:eapply transitive;[|first [apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]];unfold w,budget;ArithmeticFusedZeroSelection.pick. }
 pose (normal:=ArithmeticTypedSourceTransfer.auxiliary J K1 L ArithmeticNormalizedProgram.Normal _ inc n0).
 pose (atomic:=ArithmeticFusedZeroApplication.normal_nonlambda J L _ _ ml normal no).
 pose (op:=ArithmeticFusedZeroHead.from_head J L (rn h r) (rn h n) (rn h f) (rn h u) ml atomic ltac:(unfold w,budget;ArithmeticFusedZeroSelection.pick)).
 cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticHereditaryFunctionality.apply_unique J (ArithmeticFusedBinderAssembly.worker L));[exact (ArithmeticFusedBinderAssembly.functional _ _ ml)| |exact op].
 eapply (ArithmeticTypedDestinationCarriers.worker J K1 L);[exact m|exact ml|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ inc)))|
 unfold w,budget;ArithmeticFusedZeroSelection.pick|exact rr].
Defined.
Definition beta G K p n f u v z (mk:derives G (conditions K)) (mp:derives G (frame p)) (nf:derives G (NF K n f)) (nu:derives G (NF K n u))
 (row:derives G (applied K one n f u v)) (effect:derives G (ArithmeticParallelPassViewSyntax.beta p f u z)):derives G (Eq v z).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact effect]. unfold ArithmeticQuantifierBlocks.raise.
 pose (h:=fun i:nat=>2+i). match goal with |-derives (?F::?J) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticParallelPassViewSyntax.radius p) G F) end.
 pose proof (move _ mk) as mm;rewrite conditions_rename in mm. pose proof (move _ mp) as m0;rewrite ArithmeticParallelPassObservation.frame_rename in m0.
 pose proof (move _ nf) as ff;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in ff.
 pose proof (move _ nu) as uu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in uu.
 pose proof (move _ row) as rr;rewrite ArithmeticHereditaryFacts.fact_rename in rr;cbn [map] in rr.
 match goal with |-derives (?F::?J) _=>pose (eq:=and_left _ _ _ (here J F));pose (raw:=and_right _ _ _ (here J F)) end.
 eapply (ArithmeticFusedOuterPassBeta.agree _ (rename_parameters h K) (act h p) (rn h n) (Var 1) (Var 0) (rn h u) (rn h v) (rn h z));
 [exact mm|exact m0| |exact uu| |exact raw].
 - eapply ArithmeticFactTransport.transport;[|exact ff];repeat first [split|apply eq_reflexivity|exact eq|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact rr];repeat first [split|apply eq_reflexivity|exact eq|exact tt].
Defined.
Definition agree G K p n f u v z (mk:derives G (conditions K)) (mp:derives G (frame p))
 (nf:derives G (NF K n f)) (nu:derives G (NF K n u)) (row:derives G (applied K one n f u v))
 (ef:derives G (ArithmeticParallelPassViewSyntax.effect p f u z)):derives G (Eq v z).
Proof.
 eapply or_elim;[exact ef| |].
 - eapply transitivity;[eapply neutral;[apply under;exact mk|apply under;exact nf|eapply and_left;apply here|apply under;exact row]|
 apply symmetry;eapply and_right;apply here].
 - eapply beta;[apply under;exact mk|apply under;exact mp|apply under;exact nf|apply under;exact nu|apply under;exact row|apply here].
Defined.
End ArithmeticFusedOuterPassEffect.
Print Assumptions ArithmeticFusedOuterPassEffect.agree.
