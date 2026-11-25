(** Re-enter the actual beta application endpoint when its computed function
    is not a lambda. The continuation supplies the function, argument, domain, codomain, and
    classifier typing/formation results. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticNeutralScopeInputs ArithmeticNeutralDependentSquare ArithmeticNeutralRawResult ArithmeticNeutralCompletedSquare ArithmeticNeutralLiteralProduct
 ArithmeticNeutralReadbackChildren ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralProductHistory ArithmeticNeutralCommonSubstitutions ArithmeticNeutralApplicationTyping ArithmeticNeutralClassifierReadback
 ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticNormalizedApplicationOrigin ArithmeticSelectedSourceHistories ArithmeticTypedSourceImages
 ArithmeticProjectedSourceReserve ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticProductResidualHistories
 ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticSourceSubstitutionReadbackPrice ArithmeticFormulaActions.
Module ArithmeticNeutralLiteralEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation raw P op vals:=(fact (syntax_table P)(Succ(syntax_bound P)) op vals).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation wt0:=ArithmeticNeutralProductHistory.raw.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation tcost:=ArithmeticNeutralTraceReadback.budget.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition smaller Q n D F arg A B z ca cb:=And (typed Q n D F (pi A B))(And (typed Q n D arg A)
 (And (typed Q n D A (srt ca))(And (typed Q (Succ n)(xt D A) B (srt cb))(typed Q n D z (srt cb))))).
Definition square_slots n x s C dc dx r z hc arg B a' b' b0 xl A K i:=nth i [n;x;s;C;dc;dx;r;z;hc;arg;B;a';b';b0;xl;A;K] Zero.
Definition typing_slots n D F a z A B ca cb av bv i:=nth i [n;D;F;a;z;A;B;ca;cb;av;bv] Zero.
Definition retype G Q v n D u F a A B z g ca av cb bv (M:derives G (conditions Q))
 (BS:derives G (Le (it 1100 v)(syntax_bound Q)))(BN:derives G (Le (it 1100 v)(normal_bound Q)))(N:derives G (Le n v))(D0:derives G (Le D v))
 (UU:derives G (Le u (it 301 v)))(ZZ:derives G (Le z (it 301 v)))(E:derives G (Eq u (app F a)))(G0:derives G (Eq cb g))
 (NL:derives G (Not(lambda F)))(NA:derives G (raw Q Natural [ca;av]))(NB:derives G (raw Q Natural [cb;bv]))
 (C:derives G (smaller Q n D F a A B z ca cb))(sq:derives G (ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a B z)):derives G (endpt Q n D u z g).
Proof.
 pose (t:=typing_slots n D F a z A B ca cb av bv).
 assert (w:derives G (ArithmeticNeutralApplicationTyping.conclusion Q t)).
 { eapply (ArithmeticNeutralApplicationTyping.application G Q (it 301 v) t);[exact M| |exact sq| | | | |eapply left_equality;[exact E|exact UU]|exact ZZ].
   - unfold ArithmeticNeutralApplicationTyping.children,t,typing_slots;cbn [nth];repeat first [solve [near C]|solve [exact NA]|solve [exact NB]|solve [exact NL]|apply and_intro];try match goal with |- ?G=>idtac "unresolved child:" G;fail 1 end.
   - rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (256+301) 1100);lia|exact BS].
   - rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (256+301) 1100);lia|exact BN].
   - eapply transitive;[exact N|apply ArithmeticTermTowerBounds.increasing].
   - eapply transitive;[exact D0|apply ArithmeticTermTowerBounds.increasing]. }
 pose proof (symmetry _ _ _ E) as rev.
 assert (gs:derives G (Eq (srt cb)(srt g))) by (unfold srt,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact G0]).
 apply and_intro;[|apply and_intro;[|apply and_intro;[|get w]]];eapply ArithmeticFactTransport.transport;[|eapply and_left;exact w| |eapply and_left;eapply and_right;exact w| |eapply and_left;do 2 eapply and_right;exact w];eqs.
Qed.
Theorem classifier_at G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 V K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))
 (MQ:derives G (conditions Q))(grant:derives G (And (Le (it 3413 v)(syntax_bound Q))(Le (it 3413 v)(normal_bound Q))))
 (NQarg:derives G (nf Q(p 2) V))(NQbody:derives G (nf Q(Succ(p 2)) bb))(NQtype:derives G (nf Q(p 2) z)):
 derives G (ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)(p 2) V bb z).
Proof.
 pose (P:=at_model w);pose (n:=p 2);pose (x:=wx 7);pose (t:=p 12).
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as rm;destruct rm as [MP oldMQ inc ps pn bs bn nn dd].
 pose proof (ArithmeticNeutralRawResult.room _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as rawroom.
 pose proof (ArithmeticNeutralLiteralProduct.width _ _ _ (ArithmeticNeutralRawResult.start_height _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O)) as rw.
 assert (rw256:derives G (Le (wt0 w)(it 256 v))) by (eapply transitive;[exact rw|apply ArithmeticTermTowerBounds.height_monotone;lia]).
 destruct O as [[trip og bg rr da cod body operand] guard last orig_frame term_t type_t].
 assert (typea:derives G (ty P (Succ n)(xt(p 3)(wa 7)) arg A)) by (get origin).
 assert (typeb:derives G (ty P (Succ(Succ n))(xt (xt(p 3)(wa 7)) A) B (srt cb))) by (get origin).
 assert (inn:derives G (Le (Succ n) v)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [Succ n;xt(p 3)(wa 7);arg;A] 0 typea)|exact pn]).
 assert (nx:derives G (nf P n x)) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact operand).
 assert (rx:derives G (read P n x (wx 4) x)) by (eapply ArithmeticTypedSourceImages.self;eapply ArithmeticTypedSourceImages.subject;exact operand).
 assert (nt:derives G (nf P (Succ n)(wt 7))) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact body).
 pose proof (and_right _ _ _ (ArithmeticSourceBetaApplicationParts.children G P (Succ n)(wt 7) f arg MP nt E)) as na.
 pose (bc:=tcost q1 (Succ n) bb t v);pose (s0:=square_slots n x s (wc 7) dc (wx 4) t z h arg B V bb br0 lift (wa 7) bc).
 pose proof (ArithmeticNeutralReadbackChildren.codomain G Q v (wt0 w) R q1 n x A B prod t lift ar br0 aa bb L H MQ NQbody Sc Frm Price Branches ltac:(eapply transitive;[exact inn|apply ArithmeticTermTowerBounds.increasing]) rw256 UP) as codpack.
 assert (facts0:derives G (ArithmeticNeutralDependentSquare.facts P Q v q s0)).
 { unfold ArithmeticNeutralDependentSquare.facts,s0,square_slots;cbn [nth];repeat first [exact MP|exact MQ|exact orig_frame|exact ps|exact pn|exact rawroom|get grant|get origin|exact rx|exact type_t|exact NQtype|exact inn|get codpack|exact (transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [Succ(Succ n);xt (xt(p 3)(wa 7)) A;B;srt cb] 2 typeb) pn)|exact (transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing [Succ n;xt(p 3)(wa 7);arg;A] 2 typea) pn)|exact (transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal [n;x] 1 nx) pn)|apply and_intro]. }
 assert (data:ArithmeticNeutralDependentSquare.data G P Q v q s0).
 { eapply (ArithmeticNeutralScopeInputs.collect G P Q v q s0 _ _ A (srt cb));[exact facts0|exact typeb|exact typea|exact nx| | |].
   - exists (syntax_bound P),(syntax_table P);split;[split;[exact (original_model _ _ MP)|eapply transitive;[exact ps|apply ArithmeticTermTowerBounds.increasing]]|get origin].
   - exists (wt0 w),R;split;[split;[exact Raw|exact rw256]|get Branches].
   - exists (wt0 w),R;split;[split;[exact Raw|exact rw256]|get Branches]. }
 pose proof (ArithmeticNeutralDependentSquare.square G P Q v q s0 q0 K data P0 HA na nx NQarg) as square;exact square.
Qed.
Theorem classifier G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 V K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))
 (NQarg:derives G (nf (at_model b)(p 2) V))(NQbody:derives G (nf (at_model b)(Succ(p 2)) bb))(NQtype:derives G (nf (at_model b)(p 2) z)):
 derives G (ArithmeticNeutralClassifierReadback.receipt (syntax_bound(at_model b))(syntax_table(at_model b))(normal_bound(at_model b))(normal_table(at_model b))(p 2) V bb z).
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as rm;destruct rm as [MP MQ inc ps pn bs bn nn dd].
 eapply (classifier_at G (at_model b) e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 V K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod);[exact O|exact E|exact P0|exact HA|exact origin|exact Raw|exact Frm|exact Price|exact Sc|exact UP|exact Branches|exact MQ|exact (ArithmeticProjectedSourceReserve.beta 3413 ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O)|exact NQarg|exact NQbody|exact NQtype].
Qed.
Theorem finish G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))(NL:derives G (Not(lambda F)))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))(Grade:derives G (Eq cb (p 13)))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))
 (C:derives G (smaller (at_model b)(p 2)(p 3) F V aa bb z ca cb)):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 pose (P:=at_model w);pose (Q:=at_model b);pose (n:=p 2);pose (x:=wx 7);pose (t:=p 12).
 pose proof (classifier G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 V K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod O E P0 HA origin Raw Frm Price Sc UP Branches ltac:(near C) ltac:(near C) ltac:(near C)) as square.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as rm;destruct rm as [MP MQ inc ps pn bs bn nn dd].
 pose proof (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as limits.
 destruct O as [[trip og bg rr da cod body operand] guard last orig_frame term_t type_t].
 pose proof (ArithmeticSourceBetaApplicationParts.neutral G v q q0 n (wa 7)(wt 7) f arg x t u F V j I K orig_frame P0 E term_t HF HA NL) as eu.
 eapply (retype G Q v n (p 3) u F V aa bb z (p 13) ca av cb bv);[exact MQ|exact bs|exact bn|exact nn|exact dd|get limits|get limits|exact eu|exact Grade|exact NL|eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|get origin]|eapply ArithmeticTypedSourceTransfer.numeric;[exact inc|get origin]|exact C|exact square].
Qed.
End ArithmeticNeutralLiteralEndpoint.
Print Assumptions ArithmeticNeutralLiteralEndpoint.finish.
