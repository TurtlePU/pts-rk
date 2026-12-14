(** The measured substitution receives two real cuts. The classifier cut on
    the constant sort is constructed in a fixed, slightly larger raw model. *)
From Stdlib Require Import List Lia.
From ManuscriptNestedFamily Require Source.
From ManuscriptMeasuredRoot Require Intake.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticScopeSerialization ArithmeticSubstitutionConstructors
 ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation root:=ManuscriptMeasuredRoot.Intake.data.
Local Abbreviation U:=(unary TSort).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition width W:=it 96 W.
Definition grades (e:env) i:=nth i[e 3;e 4;e 5;e 10;e 6;e 7;e 8;U(e 11);e 9;U(e 11)]Zero.
Definition payload(e:env):=pair_term(e 7)(pair_term(e 22)(e 6)).
Lemma serialize G W:le G(ArithmeticSerializationBounds.limit W)(width W).
Proof.
 change(ArithmeticSerializationBounds.limit W)with(subst_term(fun _=>W)(ArithmeticSerializationBounds.limit(Var 0))).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros;apply reflexive|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Theorem rows G e (D:Source.data G e) R (dst:derives G(model(width(e 0))R(Succ(width(e 0))))):
 root G(width(e 0))R(e 0)(e 2)(grades e)(e 13)(e 14)(e 15)(e 16)(e 21)
  Intake.Origin.equal_case(payload e).
Proof.
 destruct D as [raw dim n ctx sc sn gr sub arg dh fm bh seed eqn sq kq charge cap rise].
 pose(inc:=ArithmeticTermTowerBounds.increasing 96 G(e 0)).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs inc raw dst).
 constructor;try solve[exact dst|exact dim|exact dh|exact bh|apply copy;assumption].
 pose(code:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ raw dst(serialize G(e 0))sc).
 apply(ArithmeticSubstitutionConstructors.copy G false _ _ Zero(e 7)(e 11)(e 12) dst code(copy _ _ gr)(eq_reflexivity _ _)).
 set(s:=fun i=>match i with 0=>e 7|_=>e 11 end).
 pose(X:=invoke Substitute[Zero;Var 0;U(Var 1);U(Var 1)]).
 assert(fit:forall i,le G(s i)(e 0))by(intros [|i];[exact(Workspace.field _ _ _ _ _ 1 sc)|exact(Workspace.field _ _ _ _ _ 0 gr)]).
 refine(transitive _ _ _ _ (ArithmeticTermTowerBounds.expression_bound X G s(e 0)fit) _).
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Print Assumptions rows.
