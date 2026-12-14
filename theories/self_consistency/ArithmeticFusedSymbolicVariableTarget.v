(** The original variable rule reconstructs either copied variable once
    its target lookup is known. At the selected cutoff the physical ReadN
    row identifies its output with the typed normal replacement itself. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn
 ArithmeticCapturedBinderRows ArithmeticSubstitutionVariableCases ArithmeticVariableEndpointTyping ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets
 ArithmeticNormalReadIdentity ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDiscreteOrder ArithmeticArgumentPruning ArithmeticFactTransport.
Module ArithmeticFusedSymbolicVariableTarget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation get Q D n T:=(fact (syntax_table Q)(Succ(syntax_bound Q))Lookup [D;n;T]).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation facts:=ArithmeticFusedSymbolicVariableSource.facts. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation var:=(unary TVar).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let p:=constr:(and_right _ _ _ H) in field p].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition copy G Q Z n D name i V z (mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (n0:derives G (Le n(radius(normal_bound Q))))(d0:derives G (Le D(radius(normal_bound Q))))(v0:derives G (Le V(radius(normal_bound Q))))
 (z0:derives G (Le z(radius(normal_bound Q))))(formed:derives G (wf Z n D))(numeric:derives G (num Q name i))
 (within:derives G (Le(Succ i)n))(target:derives G (get Z D i V))(out:derives G (Eq(var name)z)):derives G (ty Z n D z V).
Proof.
 pose (L:=radius(normal_bound Q)). assert (nb:derives G (Le name L)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply left_equality;[apply symmetry;exact out|exact z0]]. }
 pose (room:=ArithmeticVariableEndpointTyping.room G n D name V L n0 d0 nb v0).
 pose (nv:=ArithmeticTypedSourceTransfer.numeric G Q Z Natural _ incl numeric).
 pose (value:=ArithmeticVariableEndpointTyping.at_code G Z n D name i V _ mz formed nv target within room (and_left _ _ _ pay)(and_right _ _ _ pay)).
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ value)];eqs.
Qed.
Definition selected G Q Z n D U h z V (mz:derives G (conditions Z))(incl:derives G (inc Q Z))(operand:derives G (typed Z n D U V))(obs:derives G (read Q n U h z)):derives G (ty Z n D z V).
Proof. pose (rd:=ArithmeticTypedSourceTransfer.auxiliary G Q Z ArithmeticNormalizedProgram.ReadN _ incl obs).
 pose (e:=ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ _ _ _ _ (normal_model _ _ mz)(and_right _ _ _ operand) rd).
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ operand)];eqs. Qed.
Definition needed mode Z n D U V i:=match mode with Selected=>typed Z n D U V|_=>get Z D i V end.
Definition obligations G Q Z n C k U a T x h z D V:=forall J f mode i b,mv G J f->
 derives J (facts mode (rename_parameters f Q)(rn f n)(rn f C)(rn f k)(rn f U)(rn f a)(rn f T)(rn f x)(rn f h)(rn f z)i b)->
 derives J (needed mode (rename_parameters f Z)(rn f n)(rn f D)(rn f U)(rn f V)i).
Definition physical G Q Z n C k U t a T x h z D V (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (n0:derives G (Le n(radius(normal_bound Q))))(d0:derives G (Le D(radius(normal_bound Q))))(v0:derives G (Le V(radius(normal_bound Q))))
 (z0:derives G (Le z(radius(normal_bound Q))))(cut:derives G (Le k n))(formed:derives G (wf Z n D))
 (source:derives G (ty Q (Succ n) C t T))(op:derives G (row Q n k U t x h z))(shape:derives G (Eq t(var a)))
 (solve:obligations G Q Z n C k U a T x h z D V):derives G (ty Z n D z V).
Proof.
 eapply ArithmeticFusedSymbolicVariableSource.select;[exact mq|exact source|exact op|exact shape|];intros J f mode i b m data;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose (target:=solve J f mode i b m data). pose proof (m _ mz) as mm;rewrite conditions_rename in mm. pose proof (m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof (m _ pay) as pp;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in pp.
 pose proof (m _ n0) as bn;pose proof (m _ d0) as bd;pose proof (m _ v0) as bv;pose proof (m _ z0) as bz;
 unfold radius in bn,bd,bv,bz;cbn [rename_formula] in bn,bd,bv,bz;rewrite ArithmeticTermTowerBounds.iterate_rename in bn,bd,bv,bz.
 pose proof (m _ formed) as ww;unfold wf in ww;rewrite ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.fact_rename in ww.
 pose (P:=rename_parameters f Q). pose (W:=rename_parameters f Z).
 destruct mode.
 - eapply (copy J P W (rn f n)(rn f D)(rn f a)i (rn f V)(rn f z)mm ii pp bn bd bv bz ww);[field data|eapply (transitive J (Succ i)(rn f k)(rn f n));[field data|exact (m _ cut)]|exact target|field data].
 - eapply selected;[exact mm|exact ii|exact target|field data].
 - eapply (copy J P W (rn f n)(rn f D)b i (rn f V)(rn f z)mm ii pp bn bd bv bz ww);[field data|apply ArithmeticDiscreteOrder.reflects;field data|exact target|field data].
Qed.
End ArithmeticFusedSymbolicVariableTarget.
Print Assumptions ArithmeticFusedSymbolicVariableTarget.physical.
