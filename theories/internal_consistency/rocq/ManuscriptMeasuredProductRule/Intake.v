(** The two equality children use the same old declaration. Select the
    right endpoint of each child at its own physical height allowance. *)
From Stdlib Require Import List Lia.
From ManuscriptBinderBudget Require Wide.
From ManuscriptMeasuredRules Require Classifier Stronger Ports.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationEquality Require Joint.
From ManuscriptMeasuredBinder Require Products Projection Bank.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationHeight Require Depth.
From SourceInduction Require Assembler.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticTypedSourceContextOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation op:=RuleGraph.product_eq.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Definition parent a p q:=RuleGraph.digit op a[p;q].
Definition domain(a:env):=ej(a 0)(a 1)(a 4)(a 5)(U(a 8)).
Definition family(a:env):=ej(a 3)(ext(a 1)(a 4))(a 6)(a 7)(U(a 9)).
Definition bill W R lo out a p q:=Assembler.ticket 2 8140 Classifier.joint W R out(codes[p;q])(RuleGraph.kids op a)lo.
Record data G W R lo out a p q :Type:=Data {
 short:derives G(Ports.ticket W R lo out op a[p;q]);
 domain_tree:derives G(tree W R p(domain a)); family_tree:derives G(tree W R q(family a));
 domains:derives G(Joint.sides lo p(a 0)(a 1)(a 4)(a 5)(U(a 8)));
 families:derives G(Joint.sides lo q(a 3)(ext(a 1)(a 4))(a 6)(a 7)(U(a 9)))
}.
Theorem take G W R lo out a p q (node:derives G(tree W R(parent a p q)(RuleGraph.label op a)))
 (fund:derives G(bill W R lo out a p q)):data G W R lo out a p q.
Proof.
 pose(short:=Stronger.forget G W R lo out op a[p;q]eq_refl node(Wide.narrow _ _ _ _ _ _ _ _ _ fund)).
 constructor;[exact short| | | |].
 - exact(and_left _ _ _(Ports.child _ _ _ _ _ op a[p;q]0 eq_refl ltac:(cbn;lia)short)).
 - exact(and_left _ _ _(Ports.child _ _ _ _ _ op a[p;q]1 eq_refl ltac:(cbn;lia)short)).
 - exact(Ports.sides _ _ _ _ _ op a[p;q]0 _ _ _ _ _ eq_refl ltac:(cbn;lia)eq_refl short).
 - exact(Ports.sides _ _ _ _ _ op a[p;q]1 _ _ _ _ _ eq_refl ltac:(cbn;lia)eq_refl short).
Qed.
Definition declaration(a:env):=tj(a 0)(a 1)(a 5)(U(a 8)).
Definition old_body(a:env):=tj(a 3)(ext(a 1)(a 4))(a 7)(U(a 9)).
Definition new_body(a:env):=tj(a 3)(ext(a 1)(a 5))(a 7)(U(a 9)).
Theorem selected G W R lo out a p q S H
 (node:derives G(tree W R(parent a p q)(RuleGraph.label op a)))
 (fund:derives G(bill W R lo out a p q))
 (raw:derives G(model lo S(Succ lo)))(dim:derives G(Depth.model lo H)):
 derives G(And(ManuscriptFormationGraph.MeasuredRow.pack lo S lo H(declaration a)p)
              (ManuscriptFormationGraph.MeasuredRow.pack lo S lo H(old_body a)q)).
Proof.
 destruct(take _ _ _ _ _ _ _ _ node fund)as [s dt ft d f].
 exact(and_intro _ _ _ (Bank.common _ _ _ _ _ _ raw dim(and_right _ _ _ d))
                       (Bank.common _ _ _ _ _ _ raw dim(and_right _ _ _ f))).
Qed.
Print Assumptions take.
Print Assumptions selected.
