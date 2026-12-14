(** Reconstruct both endpoint shifts and bound the new signed or contextual
    certificate by the square of its exact old code. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticPairSquaring ArithmeticPairDeductions.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptProbeDepth Require DepthCalls.
From ManuscriptSignedShift Require Export Install.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition component r x i:=nth i(EquationProgram.fields r x)Zero.
Definition out r x w i:=component r(target r(x 0)w)i.
Ltac sg:=match goal with d:derives _ (point _ _ _)|-_=>first[exact(and_left _ _ _ d)|
 exact(lhs _ _ _ _ d ltac:(discriminate))|exact(rhs _ _ _ _ d ltac:(discriminate))]end.
Ltac index_fit B t:=match t with ?x ?i=>exact(B i ltac:(cbn;lia))end.
Lemma shifted G a r x k w (F:derives G(setup a))(K:derives G(Le k(x 0)))(B:regs_fit G(a 0)r x)
 (H:heads_fit G(a 0)r x)(P:children G a(inputs r x k)w):
 (derives G(graph(a 6)(a 7)k(component r x 2)(out r x w 2))*
  derives G(graph(a 6)(a 7)k(component r x 3)(out r x w 3)))%type.
Proof.
 assert(K0:derives G(Le k(a 0)))by(eapply transitive;[exact K|exact(B 0 ltac:(destruct r;cbn;lia))]).
 destruct r;repeat match goal with p:EquationProgram.parent|-_=>destruct p end;
 read P;split;try solve[sg].
 all: try solve[eapply(RawBuild.node _ a PiNode);[exact F|exact K0|apply B;cbn;lia|apply B;cbn;lia|sg|sg]].
 all: try solve[eapply(RawBuild.node _ a LamNode);[exact F|exact K0|apply B;cbn;lia|apply B;cbn;lia|sg|sg]].
 all: try solve[eapply(RawBuild.node _ a AppNode);[exact F|exact K0|apply B;cbn;lia|apply B;cbn;lia|sg|sg]].
 assert(lam_fit:derives G(Le(binary TLam(x 1)(x 2))(a 0))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,DepthCalls.bin_left|exact(H 2)]. }
 eapply(RawBuild.node _ a AppNode);[exact F|exact K0|exact lam_fit|exact(B 3 ltac:(cbn;lia))| |sg].
 eapply(RawBuild.node _ a LamNode);[exact F|exact K0|exact(B 1 ltac:(cbn;lia))|exact(B 2 ltac:(cbn;lia))|sg|sg].
Qed.
Lemma certificate G a r x k w (F:derives G(setup a))(P:children G a(inputs r x k)w):
 derives G(Le(out r x w 1)(bound(component r x 1))).
Proof.
 cases r;read P;unfold out,component;cbn[EquationProgram.fields target nth];
 repeat first[apply ArithmeticPairSquaring.unary_bound|apply ArithmeticPairSquaring.binary_bound|
 apply ArithmeticPairSquaring.changed_tag|
 solve[match goal with d:derives _ (point _ _ _) |- _=>exact(equation_size _ _ _ _ d ltac:(discriminate))end]|
 solve[eapply(size _ _ _ _ _ _ (shift_raw _ _ F));sg]].
Qed.
Print Assumptions shifted.
Print Assumptions certificate.
