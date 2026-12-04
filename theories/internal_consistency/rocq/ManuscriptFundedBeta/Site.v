(** Local evidence at a particular transformed beta redex and its two
    identical visits under the binder. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppGuards CutAppDescent.
From ManuscriptFundedBeta Require Redex.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation image:=CutSpine.act_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition fresh(a w:env)m dm A B s u:=CutAppGuards.fresh true a(w 2)(w 3)m dm A B s u(w 17)(w 18).
Definition grades G W R(a:env)(old:derives G(RuleGraph.guard W R RuleGraph.beta a)):
 (derives G(row W R Natural[a 8;a 10])*derives G(row W R Natural[a 9;a 11])*derives G(row W R Natural[a 3;Succ(a 2)]))%type.
Proof.
 unfold RuleGraph.guard in old;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_beta
  make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in old.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in old;cbn [map subst_term]in old.
 repeat split;repeat first[exact(and_left _ _ _ old)|let r:=fresh "next" in pose proof(and_right _ _ _ old)as r;clear old;rename r into old].
Qed.
Record picked G mode e w a m dm A B s u l:Type:=Picked {
 guard:derives G(RuleGraph.guard(e 5)(e 6)RuleGraph.beta(fresh a w m dm A B s u));
 shape:derives G(Eq(w 16)(binary TApp(binary TLam A s)u));
 raised:derives G(Redex.lift mode e(w 4)l);
 domain:derives G(image mode e(w 5)(w 4)(a 4)A);
 family:derives G(image mode e(Succ(w 5))l(a 5)B);
 body:derives G(image mode e(Succ(w 5))l(a 6)s);
 operand:derives G(image mode e(w 5)(w 4)(a 7)u);
 low:derives G(image mode e(w 5)(w 4)(sort(a 8))(sort(a 8)));
 high:derives G(image mode e(Succ(w 5))l(sort(a 9))(sort(a 9)));
 prices:forall i,i<7->le G(nth i [A;B;s;u;w 17;w 18;l]Zero)(e 7)
}.
Definition use G mode e w a m dm Z:=forall J f A B s u l,mv G J f->
 picked J mode(act f e)(act f w)(act f a)(rename_term f m)(rename_term f dm)A B s u l->derives J(rename_formula f Z).
