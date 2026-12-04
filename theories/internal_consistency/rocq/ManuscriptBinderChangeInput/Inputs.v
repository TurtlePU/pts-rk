(** Pay the changed-domain call directly from the original congruence and
    its two chosen physical slots. Only the first fourteen normalized
    registers are charged to the source width; the synthesized maximum and
    its numeral live in the grade receiver. *)
From Stdlib Require Import List Lia.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptChangedBinders Require Change Window Funding Typed.
From ManuscriptChangedDomain Require Guards.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticScopeConstructors ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma physical_fields G W R product a g k
 (original:derives G(RuleGraph.guard W R(Fields.op product)a)):
 forall i,i<14->le G(Fields.regs product a g k i)W.
Proof.
 destruct product;unfold RuleGraph.guard in original;
 cbn [Fields.op RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_lambda_equality
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in original;
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in original.
 all:
 let rec gather h:=lazymatch type of h with
 | derives _ (And ?a ?b)=>let one:=fresh "row" in pose proof(and_left _ _ _ h)as one;
  let next:=fresh "rows" in pose proof(and_right _ _ _ h)as next;gather next
 | _=>idtac end in gather original.
 all:intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]] inside;try lia.
 all:multimatch goal with H:derives _ (And(Le(Succ(invoke ?op ?xs))_) _) |- _=>
    first[exact(Workspace.field G W R op xs 0 H)|exact(Workspace.field G W R op xs 1 H)|
      exact(Workspace.field G W R op xs 2 H)]end.
Qed.
Definition clock product a p q b:=Window.window(RuleGraph.key(Fields.op product)a)(Intake.list0 product p q b).
Inductive case:=lambda_family_case|lambda_body_case|product_family_case.
Definition is_product s:=match s with product_family_case=>true|_=>false end.
Definition subject s (v:env):=match s with lambda_family_case=>v 6|lambda_body_case=>v 9|product_family_case=>v 7 end.
Definition classifier s(v:env):=match s with lambda_body_case=>v 6|_=>U(v 11)end.
Definition premise s (q b:term):=match s with lambda_family_case=>b|_=>q end.
Definition slot s:=match s with lambda_family_case=>2|_=>1 end.

Theorem from_intake s G W R lo a g k p q b S
 (product:=is_product s)(v:=Fields.regs product a g k)(ps:=Intake.list0 product p q b)
 (op:=Fields.op product)(cap:=clock product a p q b)
 (raw:derives G(model W R(Succ W)))(mid:derives G(model(Funding.source lo)S(Succ(Funding.source lo))))
 (guard:derives G(RuleGraph.guard W R op a))(inc:le G W lo)(parent:le G(RuleGraph.digit op a ps)W)
 (norm:Guards.source G(Funding.source lo)S v)(site:Intake.physical G W R lo product v p q b):
 Change.input G lo S v p(premise s q b)cap(subject s v)(classifier s v).
Proof.
 pose(bounds:=fun i h=>transitive _ _ _ _ (physical_fields G W R product a g k guard i h)inc).
 pose(small:=Change.visible_fit _ _ _ bounds).
 pose(fee:=ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G lo).
 assert(sc:derives G(row(Funding.source lo)S Scope[Succ(v 2);U(v 11)])).
 { apply(ArithmeticScopeConstructors.leaf G false _ _ _ _ _ mid(Guards.beta _ _ _ _ norm)(eq_reflexivity _ _)).
   eapply transitive;[|exact fee].
   exact(Workspace.pay G(invoke Scope[Succ(Var 2);U(Var 11)])(Change.visible v)lo ltac:(vm_compute;lia)small). }
 assert(clockfit:le G cap lo).
 { eapply transitive;[apply (Walk.levels G 0 4 cap ltac:(lia))|].
   exact(transitive _ _ _ _ (Window.wrap G(RuleGraph.label op a)(RuleGraph.key op a)ps)(transitive _ _ _ _ parent inc)). }
 pose(tree:=Intake.domain_tree _ _ _ _ _ _ _ _ _ site).
 refine(Change.Input _ _ _ _ _ _ _ _ _ mid norm _ _ clockfit bounds _ _ _ _).
 - eapply ArithmeticModelCarrier.original_fact;[exact(transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 512 G lo))|exact raw|exact mid|exact tree].
 - apply(Change.slots G(RuleGraph.key op a)ps 0(slot s)p(premise s q b));destruct s;reflexivity.
 - destruct s;[exact(Guards.family _ _ _ _ norm)|exact(Guards.operand _ _ _ _ norm)|exact(Guards.family' _ _ _ _ norm)].
 - destruct s;[exact sc|exact(Guards.family _ _ _ _ norm)|exact sc].
 - destruct s;first[exact(transitive _ _ _ _ (bounds 6 ltac:(lia))(ArithmeticTermTowerBounds.increasing 256 G lo))|
    exact(transitive _ _ _ _ (bounds 9 ltac:(lia))(ArithmeticTermTowerBounds.increasing 256 G lo))|
    exact(transitive _ _ _ _ (bounds 7 ltac:(lia))(ArithmeticTermTowerBounds.increasing 256 G lo))].
 - destruct s;first[exact(Workspace.pay G(U(Var 11))(Change.visible v)lo ltac:(vm_compute;lia)small)|
    exact(transitive _ _ _ _ (bounds 6 ltac:(lia))(ArithmeticTermTowerBounds.increasing 256 G lo))].
Qed.
Definition lambda_family:=from_intake lambda_family_case.
Definition lambda_body:=from_intake lambda_body_case.
Definition product_family:=from_intake product_family_case.
Print Assumptions physical_fields.
Print Assumptions lambda_family.
Print Assumptions lambda_body.
Print Assumptions product_family.
