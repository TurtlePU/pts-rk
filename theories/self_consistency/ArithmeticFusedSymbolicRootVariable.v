(** Removing the newest declaration preserves an arbitrary variable
    classifier. The older-variable case reads its actual predecessor
    lookup, and the selected case reads the actual argument classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicVariableTarget ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn
 ArithmeticCapturedBinderRows ArithmeticCapturedLowerEntry ArithmeticProjectedBinderWeakening ArithmeticSubstitutionVariableCases ArithmeticSelectedVariableClassifier ArithmeticShiftCancellation ArithmeticNormalReadIdentity
 ArithmeticTypingContext ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer ArithmeticDiscreteOrder ArithmeticPairDeductions ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation ArithmeticDomainDeductions.
Module ArithmeticFusedSymbolicRootVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation rn:=rename_term. Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation get Q D i A:=(fact(syntax_table Q)(Succ(syntax_bound Q)) Lookup[D;i;A]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition selected G Q n D A U T raw h V (mq:derives G(conditions Q))(lk:derives G(get Q (xt D A)Zero T))(normal:derives G(norm Q n A))
 (op:derives G(row Q n Zero U T raw h V)):derives G(Eq A V).
Proof. pose (shift:=ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ (original_model _ _ mq)lk).
 pose (cancel:=ArithmeticShiftCancellation.cancel _ _ _ _ _ _ _ _ (original_model _ _ mq)shift(and_left _ _ _ op)).
 eapply (ArithmeticNormalReadIdentity.readback_identity G true);[exact (normal_model _ _ mq)|exact normal|eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ op)];eqs].
Qed.
Definition at_zero G Q Z n D A U t a T x h z y j V (mq:derives G(conditions Q))(mz:derives G(conditions Z))(incl:derives G(inc Q Z))(pay:derives G(price Q Z))
 (operand:derives G(typed Q n D U A))(normal:derives G(norm Q n A))(ty0:derives G(ty Q (Succ n)(xt D A)t T))
 (sub0:derives G(row Q n Zero U t x h z))(cls:derives G(row Q n Zero U T y j V))(lit:derives G(Eq t(var a))):derives G(ty Z n D z V).
Proof.
 pose (qs:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)(and_left _ _ _ operand)).
 pose (wfz:=ArithmeticTypedSourceTransfer.auxiliary G Q Z ArithmeticNormalizedProgram.Wf _ incl qs).
 pose (N:=normal_bound Q). pose (r:=ArithmeticTermTowerBounds.increasing 128 G N).
 pose (bs:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[n;D;U;A]i(and_left _ _ _ operand))).
 pose (ts:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[n;x;h;z]3(and_right _ _ _ sub0))).
 pose (cs:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[n;y;j;V]3(and_right _ _ _ cls))).
 eapply (ArithmeticFusedSymbolicVariableTarget.physical G Q Z n(xt D A)Zero U t a T x h z D V mq mz incl pay);
 [exact (transitive _ _ _ _ (bs 0)r)|exact (transitive _ _ _ _ (bs 1)r)|exact (transitive _ _ _ _ cs r)|exact (transitive _ _ _ _ ts r)|apply zero|exact wfz|exact ty0|exact sub0|exact lit|].
 intros J f mode i b m data;pose(P:=rename_parameters f Q);pose(W:=rename_parameters f Z).
 unfold ArithmeticFusedSymbolicVariableSource.facts in data;rewrite ArithmeticBinaryConstructors.binary_rename in data.
 pose proof(m _ mq) as mm;rewrite conditions_rename in mm. pose proof(m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof(m _ operand) as uu;rewrite ArithmeticProjectedBinderWeakening.typed_ren in uu.
 pose proof(m _ normal) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof(m _ cls) as op;rewrite ArithmeticCapturedBinderRows.row_ren in op. pose proof(m _ qs) as ctx;unfold wf in ctx;rewrite ArithmeticNormalizedFacts.fact_rename in ctx.
 destruct mode.
 - apply false_elim;eapply imp_elim;[apply (ArithmeticDiscreteOrder.successor_impossible J i)|eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))|apply zero]].
 - pose (e:=selected J P(rn f n)(rn f D)(rn f A)(rn f U)(rn f T)(rn f y)(rn f j)(rn f V) mm (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))nn op).
   apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary J P W ArithmeticNormalizedProgram.Typing _ ii(and_left _ _ _ uu))];eqs|
   exact (ArithmeticTypedSourceTransfer.auxiliary J P W ArithmeticNormalizedProgram.Normal _ ii(and_right _ _ _ uu))].
 - eapply (ArithmeticTypedSourceTransfer.numeric J P W Lookup _ ii);eapply ArithmeticFusedSymbolicDeclarationRead.older;[exact mm|exact ctx|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))|exact op].
Qed.
Definition captured G Q Z s t x h y j a (mq:derives G(conditions Q))(mz:derives G(conditions Z))(incl:derives G(inc Q Z))(pay:derives G(price Q Z))
 (call:derives G(ArithmeticCapturedLowerEntry.row Q s t x h y j))(lit:derives G(Eq t(var a))):derives G(ty Z (s 0)(s 1)(s 5)(s 6)).
Proof. eapply (at_zero G Q Z (s 0)(s 1)(s 3)(s 2)t a(s 4)x h(s 5)y j(s 6)mq mz incl pay);
 [field call|exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ call)))|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ call))))|field call|field call|exact lit]. Qed.
End ArithmeticFusedSymbolicRootVariable.
Print Assumptions ArithmeticFusedSymbolicRootVariable.captured.
