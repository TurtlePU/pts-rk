(** The two compact original tables and every physical action needed by a
    consumer of the hidden product. The output table also scopes the operand. *)
From Stdlib Require Import List.
From ManuscriptCutScope Require Board.
From ManuscriptFormationGraph Require RuleGraph CutAppGuards.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionModelSyntax
 ArithmeticCallBounds ArithmeticDigitBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition included G C:derives G(Le C(ArithmeticRawSubstitutionModelSyntax.target C)).
Proof.
 pose(O:=ArithmeticRawSubstitutionModelSyntax.offsets C).
 pose(call:=ArithmeticRawSubstitutionBounds.call_bound G C O C Zero C C
  (reflexive _ _)(zero _ _)(reflexive _ _)(ArithmeticRawSubstitutionBounds.input_envelope G O C C)).
 exact(transitive _ _ _ _ (ArithmeticCallBounds.call_field G Substitute[C;Zero;C;C]0)
   (transitive _ _ _ _ call(ArithmeticDigitBounds.extend_left _ _ _))).
Qed.
Record result G beta W b (a:env) k z n S T A B l:=Result {
 source:derives G(model(Board.width W)S(Succ(Board.width W)));
 target:derives G(model(Board.output W)T(Succ(Board.output W)));
 paid:derives G(Le(Board.output W)b);
 guard:derives G(RuleGraph.guard(Board.width W)S(CutAppGuards.tag beta)a);
 depth:derives G(Eq(a 2)(Succ n));
 cutoff:derives G(Le k n);
 scope:derives G(row(Board.width W)S Scope[n;z]);
 lift:derives G(row(Board.output W)T Shift[Zero;z;l]);
 domain:derives G(row(Board.output W)T Substitute[k;z;a 4;A]);
 family:derives G(row(Board.output W)T Substitute[Succ k;l;a 5;B]);
 whole:derives G(row(Board.output W)T Substitute[k;z;pi(a 4)(a 5);pi A B])
}.
Arguments source {G beta W b a k z n S T A B l} _.
Arguments target {G beta W b a k z n S T A B l} _.
Arguments paid {G beta W b a k z n S T A B l} _.
Arguments guard {G beta W b a k z n S T A B l} _.
Arguments depth {G beta W b a k z n S T A B l} _.
Arguments cutoff {G beta W b a k z n S T A B l} _.
Arguments scope {G beta W b a k z n S T A B l} _.
Arguments lift {G beta W b a k z n S T A B l} _.
Arguments domain {G beta W b a k z n S T A B l} _.
Arguments family {G beta W b a k z n S T A B l} _.
Arguments whole {G beta W b a k z n S T A B l} _.
Definition target_scope G beta W b a k z n S T A B l (out:result G beta W b a k z n S T A B l):
 derives G(row(Board.output W)T Scope[n;z]).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (included G(Board.width W))(source out)(target out)(scope out)). Qed.
Arguments target_scope {G beta W b a k z n S T A B l} _.
