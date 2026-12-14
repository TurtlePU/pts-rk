(** At a copied, zero-capped lambda head the first decorated sweep really
    contracts. Its right operand undergoes exactly one sweep and the
    resulting argument is substituted into the original labelled body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticPairDeductions
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticLiftedPassCases ArithmeticLiftedPassFunctionality ArithmeticWorkerBodyParallelProgram ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps
 ArithmeticApplicationRouteSplitSweep ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicZeroSweep.
Module ArithmeticFusedSymbolicImmediateBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation row:=ArithmeticRankedRedexCases.entry.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation node:=ArithmeticApplicationRouteSplitSweep.node. Local Abbreviation observations:=ArithmeticLiftedPassCases.observations.
Local Abbreviation dest:=ArithmeticLiftedPassProgram.dest. Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation fn:=ArithmeticLiftedPassProgram.function. Local Abbreviation fl:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Definition effect (p:fs) n body r x xl u a y b:=And (seen p n x xl y b)(cp (box p) Zero y b body r u a).
Lemma effect_ren p n body r x xl u a y b f:rename_formula f (effect p n body r x xl u a y b)=
 effect (ren f p)(rn f n)(rn f body)(rn f r)(rn f x)(rn f xl)(rn f u)(rn f a)(rn f y)(rn f b).
Proof. unfold effect;cbn [rename_formula];rewrite ArithmeticLiftedPassFunctionality.seen_ren,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.
Definition at_node G P Q dn n A body g i l r grade h x xl outer u a k s F
 (mp:derives G (model P))(mq:derives G (tables Q))
 (cap:derives G (row P Zero dn (lam A body)(bind g i l r) grade h))
 (depth:derives G (Eq(s 0)n))(src:derives G (Eq (app (s 1)(s 2))(app (lam A body)x)))
 (dec:derives G (Eq (mark(s 5)(s 3)(s 4))(mark outer (bind g i l r) xl)))
 (out:derives G (Eq (dest(node k)s)u))(tag:derives G (Eq (label(node k)s)a))(D:derives G (observations Q (node k)s))
 (use:forall y b,derives G (effect Q n body r x xl u a y b)->derives G F):derives G F.
Proof.
 pose (labs:=ArithmeticPairDeductions.second _ _ _ _ _ dec).
 assert (L:derives G (seen Q (s 0)(lam A body)(bind g i l r)(fn(node k)s)(fl(node k)s))).
 { eapply ArithmeticFactTransport.transport;[|destruct k;eapply and_left;exact D].
   repeat first [split|exact tt|apply eq_reflexivity|eapply binary_first;exact src|eapply ArithmeticPairDeductions.first;exact labs]. }
 pose (fix0:=ArithmeticFusedSymbolicZeroSweep.fixed G P Q dn (lam A body)(bind g i l r) grade h (s 0) _ _ mp cap mq L).
 destruct k as [hd|].
 - apply false_elim;pose (bad:=and_left _ _ _ fix0);destruct hd.
   all:eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
 - eapply (use (s 8)(s 10));apply and_intro.
   + eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact D].
     repeat first [split|exact tt|apply eq_reflexivity|exact depth|eapply binary_second;exact src|eapply ArithmeticPairDeductions.second;exact labs].
   + pose (bd:=binary_second _ _ _ _ _ _ (and_left _ _ _ fix0)).
     pose (bl:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ (and_right _ _ _ fix0))).
     apply and_intro;[eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact D]|
      eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact D]].
     all:repeat first [split|exact tt|apply eq_reflexivity|exact bd|exact out|exact bl|exact tag].
Defined.
Theorem first G P Q dn n A body g i l r grade h x xl outer u a F
 (mp:derives G (model P))(mq:derives G (tables Q))(cap:derives G (row P Zero dn (lam A body)(bind g i l r) grade h))
 (sw:derives G (seen Q n (app (lam A body)x)(mark outer (bind g i l r) xl)u a))
 (go:forall J f y b,ext G J f->derives J (effect (ren f Q)(rn f n)(rn f body)(rn f r)(rn f x)(rn f xl)(rn f u)(rn f a)y b)->
 derives J (rename_formula f F)):derives G F.
Proof.
 eapply (ArithmeticLiftedPassCases.invert G Q n _ _ u a);[exact mq|exact sw|].
 intros J f mv k s depth src dec out tag data;rewrite binary_rename in src.
 destruct k as [b|b|hd|].
 1-2: destruct b.
 1-4: apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact src];discriminate.
 all: pose proof (mv _ mq) as mm;unfold tables in mm;rewrite ArithmeticLiftedPassProgram.model_ren in mm;
      pose proof (mv _ cap) as rr;unfold row in rr;rewrite ArithmeticRankedRedexProgram.fact_rename in rr;
      unfold bind in rr;rewrite binary_rename,!ArithmeticCallSyntax.pair_rename in rr;
      unfold mark,bind in dec;rewrite !ArithmeticCallSyntax.pair_rename in dec;rewrite binary_rename in src.
 - eapply (at_node J (ren f P)(ren f Q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Some hd) s);[exact (ArithmeticRankedOccurrenceInduction.lift_model G P J f mv mp)|exact mm|exact rr|exact depth|exact src|exact dec|exact out|exact tag|exact data|intros y b hit;exact (go J f y b mv hit)].
 - eapply (at_node J (ren f P)(ren f Q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ None s);[exact (ArithmeticRankedOccurrenceInduction.lift_model G P J f mv mp)|exact mm|exact rr|exact depth|exact src|exact dec|exact out|exact tag|exact data|intros y b hit;exact (go J f y b mv hit)].
Qed.
End ArithmeticFusedSymbolicImmediateBeta.
Print Assumptions ArithmeticFusedSymbolicImmediateBeta.first.
