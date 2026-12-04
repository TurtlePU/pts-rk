(** Synthesize the hidden dependent operator type in the two original rules.
    Inspecting its original substitution gives the very same lifted donor in
    the family action and the whole-product action needed by the operator IH. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutAppGuards RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureSubstitute Require RawAnswer FullNodes RawWrites.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticScopeConstructors ArithmeticCallArguments ArithmeticBinaryConstructors ArithmeticEquality ArithmeticTypedVariable
 ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation sub W R k z x y:=(row W R Substitute[k;z;x;y]).
Local Abbreviation shifted W R z l:=(row W R Shift[Zero;z;l]).
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Lemma scopes G (beta:bool) W R (a:env) (old:derives G(RuleGraph.guard W R(CutAppGuards.tag beta)a)):
 (derives G(row W R Scope[a 2;a 4])*derives G(row W R Scope[Succ(a 2);a 5]))%type.
Proof. destruct beta;unfold RuleGraph.guard in old;
 cbn[CutAppGuards.tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in old;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in old;split;pull old. Qed.
Theorem product G beta (a:env) C S P T n k z Z
 (incoming:derives G(RuleGraph.guard C S(CutAppGuards.tag beta)a))
 (raw:derives G(model C S(Succ C)))(dest:derives G(model P T(Succ P)))
 (pc:derives G(Le(invoke Scope[Succ n;pi(a 4)(a 5)])C))
 (fee:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target C)P))
 (depth:derives G(Eq(a 2)(Succ n)))(kn:derives G(Le k n))(arg:derives G(row C S Scope[n;z]))
 (use:forall J f A B l,mv G J f->
  derives J(Le(pi A B)(rn f P))->derives J(Le l(rn f P))->
  derives J(shifted(rn f P)(rn f T)(rn f z)l)->
  derives J(sub(rn f P)(rn f T)(rn f k)(rn f z)(rn f(a 4))A)->
  derives J(sub(rn f P)(rn f T)(Succ(rn f k))l(rn f(a 5))B)->
  derives J(sub(rn f P)(rn f T)(rn f k)(rn f z)(pi(rn f(a 4))(rn f(a 5)))(pi A B))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct(scopes _ _ _ _ _ incoming)as [dom fam].
 pose(d:=two_equal _ _ _ _ _ _ _ _ depth(eq_reflexivity _ _)dom).
 pose(b:=two_equal _ _ _ _ _ _ _ _ (ArithmeticEquality.successor _ _ _ depth)(eq_reflexivity _ _)fam).
 pose(p:=ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.PiNode _ _ _ _ _ raw d b pc).
 pose(graph:=ArithmeticExistingRawSubstitution.construct G C S P T n k z(pi(a 4)(a 5))raw dest fee arg p kn).
 eapply(RawAnswer.with_output _ _ _ _ _ _ _ graph);intros J f y move bounded image.
 rewrite ArithmeticBinaryConstructors.binary_rename in image.
 pose proof(move _ dest)as md;rewrite model_rename in md.
 eapply(FullNodes.inspect J ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ _ md image).
 intros L g A B l m shape lift domain family;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(m _ image)as whole;unfold RawWrites.sub,RawWrites.original in whole;rewrite fact_rename in whole;cbn[map]in whole;
 rewrite ArithmeticBinaryConstructors.binary_rename in whole.
 pose(h:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)shape whole).
 unfold RawWrites.sub,RawWrites.original in domain,family.
 change (derives L(shifted(rn g(rn f P))(rn g(rn f T))(rn g(rn f z))l)) in lift.
 clearbody h.
 change (derives L(sub(rn g(rn f P))(rn g(rn f T))(rn g(rn f k))(rn g(rn f z))(pi(rn g(rn f(a 4)))(rn g(rn f(a 5))))(pi A B))) in h.
 change (derives L(sub(rn g(rn f P))(rn g(rn f T))(rn g(rn f k))(rn g(rn f z))(rn g(rn f(a 4)))A)) in domain.
 change (derives L(sub(rn g(rn f P))(rn g(rn f T))(Succ(rn g(rn f k)))l(rn g(rn f(a 5)))B)) in family.
 repeat rewrite ArithmeticEquality.rename_term_comp in h.
 repeat rewrite ArithmeticEquality.rename_term_comp in lift.
 repeat rewrite ArithmeticEquality.rename_term_comp in domain.
 repeat rewrite ArithmeticEquality.rename_term_comp in family.
 apply(use L (fun i=>g(f i)) A B l).
 - intros t h0;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply m,move,h0.
 - exact(Workspace.field _ _ _ _ _ 3 h).
 - exact(Workspace.field _ _ _ _ _ 2 lift).
 - exact lift.
 - exact domain.
 - exact family.
 - exact h.
Qed.
Print Assumptions product.
