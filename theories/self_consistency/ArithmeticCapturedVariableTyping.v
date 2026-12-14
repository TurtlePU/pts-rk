(** The retained predecessor declaration in a projected variable body. Its
    shift cancels the actual classifier substitution. The readback of the
    shifted-back variable is rigid. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourcePackets ArithmeticCapturedLowerEntry ArithmeticTypingContext ArithmeticTypedSourceLeafPackets ArithmeticRigidReadback ArithmeticNeutralClassifierReadback ArithmeticNormalReadIdentity ArithmeticShiftCancellation
 ArithmeticSelectedVariableClassifier ArithmeticRetainedVariableLookup ArithmeticSubstitutionVariableValues ArithmeticVariableEndpointTyping ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticFusedCompactVariableOrigin ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCapturedIdentityTyping ArithmeticCapturedIntermediate.
Module ArithmeticCapturedVariableTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation var:=(unary TVar).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation pair Q n a b z x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a b z x h).
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac carry m H law:=let c:=fresh in pose proof (m _ H) as c;rewrite law in c;exact c.
Definition variable G Q s b x h y j a (R:derives G (row Q s b x h y j))(E:derives G (Eq b (var a))):derives G (ty Q (Succ(s 0))(xt(s 1)(s 3))(var a)(s 4)).
Proof. eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R))))];eqs. Defined.
Definition zero G Q s b x h y j a (M:derives G (conditions Q))(R:derives G (row Q s b x h y j))(E:derives G (Eq b (var a)))(N:derives G (raw Q Natural [a;Zero])):
 derives G (ty Q (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (variable _ _ _ _ _ _ _ _ _ R E) as vt.
 pose proof (ArithmeticSelectedVariableClassifier.variable_shift _ _ _ _ _ _ _ M N vt) as shift.
 assert (r:derives G (pair Q (s 0)(s 2) b (s 5) x h)) by (near R).
 assert (sx:derives G (raw Q Substitute [Zero;s 2;var a;x])) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact r];eqs).
 pose proof (ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ (original_model _ _ M) N sx) as rx.
 assert (tu:derives G (Eq (s 2)(s 5))) by (eapply (ArithmeticNormalReadIdentity.readback_identity G true);[exact (normal_model _ _ M)|near R|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact r];eqs]).
 assert (tz:derives G (Eq (s 3)(s 6))).
 { eapply (ArithmeticCapturedIdentityTyping.classifier G Q (s 0)(s 3)(s 4)(s 2)(s 6));[exact M|exact shift|near R|eapply (ArithmeticNeutralClassifierReadback.close _ _ _ _ _ _ _ _ _ y j);near R]. }
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ R))];eqs.
Qed.
Definition older_code G Q s b x h y j a i c (M:derives G (conditions Q))(R:derives G (row Q s b x h y j))(E:derives G (Eq b(var a)))
 (N:derives G (raw Q Natural [a;Succ i]))(P:derives G (raw Q Natural [c;i])):derives G (Eq (var c)(s 5)).
Proof.
 assert (r:derives G (pair Q (s 0)(s 2) b (s 5) x h)) by (near R).
 assert (sx:derives G (raw Q Substitute [Zero;s 2;var a;x])) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;exact r];eqs).
 pose proof (ArithmeticSubstitutionVariableValues.above_value _ _ _ Zero _ _ i c x (original_model _ _ M) N P (ArithmeticOrderDeductions.zero _ _) sx) as rx.
 eapply (ArithmeticRigidReadback.leaf G true);[exact (normal_model _ _ M)|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact r];eqs].
Qed.
Definition classifier G Q s b x h y j a i U (M:derives G (conditions Q))(R:derives G (row Q s b x h y j))(E:derives G (Eq b(var a)))
 (N:derives G (raw Q Natural [a;Succ i]))(L:derives G (raw Q Lookup [s 1;i;U]))(U0:derives G (nf Q (s 0) U)):
 derives G (And (Le (Succ i)(s 0))(Eq U (s 6))).
Proof.
 pose proof (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ M N (variable _ _ _ _ _ _ _ _ _ R E)) as vr.
 pose proof (ArithmeticRetainedVariableLookup.shift _ _ _ _ _ i U (s 4)(original_model _ _ M) L (and_right _ _ _ vr)) as sh.
 apply and_intro;[apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact vr|].
 eapply (ArithmeticCapturedIdentityTyping.classifier G Q (s 0) U (s 4)(s 2)(s 6));[exact M|exact sh|exact U0|eapply (ArithmeticNeutralClassifierReadback.close _ _ _ _ _ _ _ _ _ y j);near R].
Qed.
Theorem older G Q v s b x h y j a i U (M:derives G (conditions Q))(SW:derives G (Le (it 3413 v)(syntax_bound Q)))(NW:derives G (Le (it 3413 v)(normal_bound Q)))
 (D:derives G (Le (s 0) v))(C:derives G (Le (s 1) v))(Z:derives G (Le (s 6)(it 301 v)))
 (E:derives G (Eq b (var a)))(N:derives G (raw Q Natural [a;Succ i]))(L:derives G (raw Q Lookup [s 1;i;U]))(U0:derives G (nf Q (s 0) U))(R:derives G (row Q s b x h y j)):
 derives G (ty Q (s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof (classifier _ _ _ _ _ _ _ _ _ _ _ M R E N L U0) as decl;pose proof (and_left _ _ _ decl) as scope;pose proof (and_right _ _ _ decl) as z0.
 assert (wf:derives G (ArithmeticTypedSourceLeafPackets.wf Q (s 0)(s 1))) by (eapply (ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ (s 2)(s 3));[exact (normal_model _ _ M)|near R]).
 eapply (ArithmeticVariableEndpointTyping.select G Q i v);[exact M|eapply transitive;[eapply ArithmeticCallBounds.forget_successor;exact scope|exact D]|eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 128 3413);lia|exact SW]|].
 intros J g c m pred cb;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof (m _ R) as rw;rewrite ArithmeticCapturedLowerEntry.row_ren in rw;pose proof (m _ N) as nn;rewrite fact_rename in nn.
 pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 pose proof (m _ M) as mq;rewrite conditions_rename in mq.
 pose proof (older_code J (rename_parameters g Q)(act g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j)(rn g a)(rn g i) c mq rw e nn pred) as tu.
 pose proof (m _ z0) as tz;cbn [rename_formula] in tz.
 assert (paid:derives J (Le (ArithmeticVariableEndpointTyping.cost (rn g(s 0))(rn g(s 1)) c (rn g U))(it 557 (rn g v)))).
 { rewrite (ArithmeticTermTowerBounds.iterate_add 256 301);apply ArithmeticVariableEndpointTyping.room;
  [eapply transitive;[exact (m _ D)|apply ArithmeticTermTowerBounds.increasing]|eapply transitive;[exact (m _ C)|apply ArithmeticTermTowerBounds.increasing]|eapply transitive;[exact cb|apply ArithmeticTermTowerBounds.height_monotone;lia]|eapply left_equality;[apply symmetry;exact tz|pose proof (m _ Z) as zh;cbn [rename_formula] in zh;rewrite ArithmeticTermTowerBounds.iterate_rename in zh;exact zh]]. }
 assert (value:derives J (ty (rename_parameters g Q)(rn g(s 0))(rn g(s 1))(var c)(rn g U))).
 { eapply and_left;eapply (ArithmeticVariableEndpointTyping.at_code J (rename_parameters g Q) _ _ c (rn g i)(rn g U)(it 557 (rn g v)));
   [exact mq|pose proof (m _ wf) as wfg;unfold ArithmeticTypedSourceLeafPackets.wf in wfg;rewrite ArithmeticNormalizedFacts.fact_rename in wfg;exact wfg|exact pred|carry m L fact_rename|exact (m _ scope)|exact paid| |].
   all:eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 557 3413);lia|].
   - pose proof (m _ SW) as sw;cbn [rename_formula] in sw;rewrite ArithmeticTermTowerBounds.iterate_rename in sw;exact sw.
   - pose proof (m _ NW) as nw;cbn [rename_formula] in nw;rewrite ArithmeticTermTowerBounds.iterate_rename in nw;exact nw. }
 eapply ArithmeticFactTransport.transport;[|exact value];eqs.
Qed.
End ArithmeticCapturedVariableTyping.
Print Assumptions ArithmeticCapturedVariableTyping.zero.
Print Assumptions ArithmeticCapturedVariableTyping.older.
