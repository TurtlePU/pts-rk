(** A returned operator becomes the next computed callee. Its five
    computed child typings and its two observed histories determine the
    next typed row and identify the classifier with the preceding return. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticCapturedLowerEntry ArithmeticTypedSourceTransfer ArithmeticTypingFunctionality ArithmeticGuardedMixedChain
 ArithmeticGuardedMixedCharge ArithmeticGuardedOperandCases ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticTypedSourcePackets
 ArithmeticNeutralLiteralEndpoint ArithmeticNeutralClassifierReadback ArithmeticCapturedContractumReadback ArithmeticCapturedLiteralEntry
 ArithmeticNormalizedProgram ArithmeticFusedCompactVariableOrigin.
Module ArithmeticGuardedReturnOccurrence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nat0 Q a b:=(fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;b]).
Local Abbreviation pair Q:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation count:=ArithmeticGuardedMixedCharge.count. Local Abbreviation mark_head:=ArithmeticGuardedMixedCharge.head.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition same_model G Q (mq:derives G (conditions Q)):derives G (inc Q Q).
Proof. pose (m:=ArithmeticTypedSourceTransfer.joint _ _ mq);unfold inc;repeat first [exact m|apply reflexive|apply and_intro]. Defined.
(** Retain the physical row behind each selected link when the caller needs
    its bounded source occurrence and both original readback histories. *)
Record located G k i j mark Q (s:nat->term) b x h y d:=Located {
 edge:ArithmeticGuardedMixedChain.link G k (count mark k) i j;
 edge_model:ArithmeticGuardedMixedChain.target _ _ _ _ _ edge=Q;
 edge_slots:forall a,ArithmeticGuardedMixedChain.new _ _ _ _ _ edge a=s a;
 edge_body:ArithmeticGuardedMixedChain.body1 _ _ _ _ _ edge=b;
 edge_raws:(ArithmeticGuardedMixedChain.raw1 _ _ _ _ _ edge,ArithmeticGuardedMixedChain.trace1 _ _ _ _ _ edge,
   ArithmeticGuardedMixedChain.raw_type1 _ _ _ _ _ edge,ArithmeticGuardedMixedChain.type_trace1 _ _ _ _ _ edge)=(x,h,y,d);
 edge_charge:ArithmeticGuardedMixedChain.charged _ _ _ _ _ edge=mark }.
Section Consecutive.
Context (G:list formula) (P Q:parameters) (s:nat->term) (b x h y d z A B val cls a av c cv ann body x1 h1 y1 d1:term)
 (old:derives G (row P s b x h y d)) (mq:derives G (conditions Q)) (models:derives G (inc P Q))
 (previous:derives G (ty P (s 0)(s 1)(s 5)(s 6)))
 (children:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (s 0)(s 1)(s 5) z A B cls a c))
 (shape:derives G (Eq (s 5)(lam ann body))) (value:derives G (norm Q (s 0) val))
 (domain_grade:derives G (nat0 Q a av)) (body_grade:derives G (nat0 Q c cv))
 (body_history:derives G (pair Q (s 0) z body val x1 h1)) (type_history:derives G (pair Q (s 0) z B cls y1 d1)).
Let next:=slots (s 0) (s 1) z A B val cls a av c cv.
Let callee:=and_left _ _ _ children.
Let formed:=ArithmeticCapturedContractumReadback.body_typed G Q (s 0)(s 1)(s 5) A B ann body mq
 (and_right _ _ _ callee) (and_left _ _ _ callee) shape.
Definition operator:derives G (Eq (s 5)(lam A body)).
Proof. eapply transitivity;[exact shape|apply ArithmeticBinaryConstructors.binary_equal;[exact (and_left _ _ _ formed)|apply eq_reflexivity]]. Defined.
Definition alignment:derives G (Eq (s 6)(pi A B)).
Proof.
 eapply ArithmeticTypingFunctionality.type_unique;[exact (original_model _ _ mq)|exact (normal_model _ _ mq)|
 exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ models previous)|exact (and_left _ _ _ callee)].
Defined.
Definition actual:derives G (row Q next body x1 h1 y1 d1).
Proof. unfold row;repeat first [exact (and_right _ _ _ formed)|field (and_right _ _ _ children)|exact value|
 exact domain_grade|exact body_grade|exact body_history|exact type_history|apply and_intro]. Defined.
Definition locate k dom result (returned:derives G (Eq val (lam dom result))) goal
 (use:forall J f mark,mv G J f->located J (rn f k) (rn f (s 10)) (rn f cv) mark (rename_parameters f Q)
    (fun i=>rn f (next i)) (rn f body)(rn f x1)(rn f h1)(rn f y1)(rn f d1)->
   derives J (rename_formula f goal)):derives G goal.
Proof.
 pose (link0:=actual). pose (aligned:=alignment). pose (callee_shape:=operator). pose (shared:=same_model _ _ mq).
 eapply (ArithmeticGuardedMixedCharge.advance G P Q Q s next b x h y d body x1 h1 y1 d1 dom result k goal
   mq mq models shared old link0 (eq_reflexivity _ _) (eq_reflexivity _ _) aligned returned).
 intros J f mark child_ann child_body move head payment.
 eapply (use J f mark move).
 refine (let value:=ArithmeticGuardedMixedChain.Link J (rn f k) (count mark (rn f k)) (rn f (s 10)) (rn f cv)
   (rename_parameters f P) (rename_parameters f Q) (rename_parameters f Q) (fun i=>rn f (s i)) (fun i=>rn f (next i))
   (rn f b)(rn f x)(rn f h)(rn f y)(rn f d)(rn f body)(rn f x1)(rn f h1)(rn f y1)(rn f d1)
    mark (rn f dom)(rn f result) child_ann child_body _ _ _ _ _ _ _ _ head _ _ _ _ _ _ in Located _ _ _ _ _ _ _ _ _ _ _ _ value eq_refl (fun _=>eq_refl) eq_refl eq_refl eq_refl).
 - rewrite <-conditions_rename;exact (move _ mq).
 - rewrite <-conditions_rename;exact (move _ mq).
 - rewrite <-ArithmeticTypedSourceTransfer.includes_rename;exact (move _ models).
 - rewrite <-ArithmeticTypedSourceTransfer.includes_rename;exact (move _ shared).
 - pose proof (move _ old) as z0;rewrite ArithmeticCapturedLowerEntry.row_ren in z0;exact z0.
 - pose proof (move _ link0) as z0;rewrite ArithmeticCapturedLowerEntry.row_ren in z0;exact z0.
 - pose proof (move _ callee_shape) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - pose proof (move _ returned) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - apply eq_reflexivity.
 - apply eq_reflexivity.
 - pose proof (move _ aligned) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - apply eq_reflexivity.
 - apply eq_reflexivity.
 - apply eq_reflexivity.
Defined.
Definition connect k dom result (returned:derives G (Eq val (lam dom result))) goal
 (use:forall J f mark,mv G J f->ArithmeticGuardedMixedChain.link J (rn f k) (count mark (rn f k)) (rn f (s 10)) (rn f cv)->
   derives J (rename_formula f goal)):derives G goal.
Proof. eapply (locate _ _ _ returned);intros J f mark move named;exact (use J f mark move (edge _ _ _ _ _ _ _ _ _ _ _ _ named)). Defined.
End Consecutive.
End ArithmeticGuardedReturnOccurrence.
Print Assumptions ArithmeticGuardedReturnOccurrence.connect.
