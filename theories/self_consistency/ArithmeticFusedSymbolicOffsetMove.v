(** One actual retained binder extends the weakened operand and the
    telescope lookup map together, using the one fixed offset allocation
    at arbitrary source cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup
 ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetMap ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticCapturedBinderRows ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticParallelPassObservation ArithmeticTypedSourcePackets
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicOffsetMove.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort). Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation data:=ArithmeticProjectedBinderBudget.data. Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation. Local Abbreviation src:=ArithmeticProjectedBinderOffsets.origin.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition local G F v Q n d E b c cv (mf:derives G (alloc F v))(space:derives G (Le (syntax_bound Q) v))
 (d0:derives G (Le (Succ d)(width v)))(e0:derives G (Le (xt E b)(width v)))(n0:derives G (Le (Add n d)(data v)))(b0:derives G (Le b(data v)))
 (dom:derives G (typed (dst F)(Add n d) E b (srt c)))(nv:derives G (num (dst F)c cv)):
 derives G (ArithmeticProjectedBinderOffsets.local_data F (syntax_bound Q)(data v)n d E b c cv).
Proof.
 pose (p:=ArithmeticProjectedBinderBudget.local _ _ _ _ _ _ _ _ _ mf d0 e0 n0 b0 dom nv). pose (m:=and_left _ _ _ mf).
 apply and_intro;[field p|apply and_intro;[field p|apply and_intro;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p)))]]].
 eapply transitive;[exact space|eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 390)|eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ mf))|]]].
 eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound _ _ m)|exact (ArithmeticOffsetSubstitutionCarrier.source_to_raw _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))].
Qed.
Definition point G Q F v (r:nat->term) n k C E u V a b raw h y c cv
 (mq:derives G (conditions Q))(mf:derives G (alloc F v))(small:derives G (Le (syntax_bound Q)v))
 (source:derives G (src F (r 0)(r 1)(r 2)(r 3)(r 7)(r 8)))
 (age:derives G (depth (r 0) k n))(k0:derives G (Le (Succ k)(width v)))(e0:derives G (Le (xt E b)(width v)))
 (n0:derives G (Le n(data v)))(b0:derives G (Le b(data v)))(prev:derives G (pt Q F r n k C E u V))
 (op:derives G (row Q n k u a raw h b))(sh:derives G (fact(syntax_table Q)(Succ(syntax_bound Q))Shift [Zero;u;y]))
 (dom:derives G (typed (dst F)n E b (srt c)))(numeric:derives G (num (dst F)c cv)):
 derives G (ev Q F r (Succ n)(Succ k)(xt C a)(xt E b)y).
Proof.
 pose (opposite:=symmetry _ _ _ age).
 assert (typed0:derives G (typed (dst F)(Add(r 0)k)E b(srt c))) by (apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ dom)| |exact (and_right _ _ _ dom)];eqs).
 pose (paid:=local G F v Q (r 0) k E b c cv mf small k0 e0 (left_equality _ _ _ _ opposite n0)b0 typed0 numeric).
 eapply (ArithmeticProjectedBinderOffsets.advance G F (r 0)(r 1)(r 2)(r 3)k E u V(r 7)(r 8)(syntax_bound Q)(syntax_table Q)(data v)b c cv y);
 [exact (and_left _ _ _ mf)|exact source|exact (and_left _ _ _ prev)|exact paid|exact (original_model _ _ mq)|exact sh|].
 intros J f V1 move ss vv jj;rewrite ArithmeticFusedSymbolicOffsetEvidence.ev_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (move _ mf) as a0;rewrite ArithmeticProjectedBinderBudget.allocation_ren in a0.
 pose proof (move _ mq) as mm;rewrite conditions_rename in mm. pose proof (move _ prev) as pp;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in pp.
 pose proof (move _ op) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
 pose proof (move _ dom) as dn;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename in dn.
 pose proof (move _ e0) as eb;pose proof (move _ n0) as nb;pose proof (move _ b0) as bb;unfold width,data in eb,nb,bb;cbn [rename_formula] in eb,nb,bb;
 rewrite !ArithmeticTermTowerBounds.iterate_rename in eb,nb,bb;rewrite ArithmeticBinaryConstructors.binary_rename in eb.
 pose (next:=ArithmeticFusedSymbolicOffsetMap.step J (rename_parameters f Q)(O.rename_parameters f F)(rn f v)(rn f(r 0))(rn f(r 1))(rn f(r 2))(rn f(r 3))
 (rn f k)(rn f E)(rn f u)(rn f V)(rn f C)(rn f a)(rn f b)(rn f raw)(rn f h)(rn f n)V1 a0 mm (move _ small)eb nb bb (and_right _ _ _ dn)(and_left _ _ _ pp)(and_left _ _ _ (and_right _ _ _ pp))ss rr).
 assert (eqn:derives J (Eq (Add(rn f(r 0))(Succ(rn f k)))(Succ(rn f n)))) by (eapply transitivity;[apply arithmetic,addition_successor|apply successor;exact (move _ age)]).
 eapply (ArithmeticFusedSymbolicOffsetEvidence.pack _ _ _ _ _ _ _ _ _ V1);apply and_intro;[exact vv|apply and_intro;[exact next|]].
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ jj))| |exact (and_right _ _ _ (and_left _ _ _ jj))];eqs.
Qed.
End ArithmeticFusedSymbolicOffsetMove.
Print Assumptions ArithmeticFusedSymbolicOffsetMove.point.
