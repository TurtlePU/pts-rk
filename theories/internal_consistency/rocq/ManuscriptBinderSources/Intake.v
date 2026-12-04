(** Present the physical domain, both sides of the second premise and the
    original family premise of lambda equality at their exact source keys. *)
From Stdlib Require Import List Lia.
From ManuscriptBinderSources Require Fields.
From ManuscriptBinderBudget Require Wide.
From ManuscriptChangedDomain Require Guards Finish.
From ManuscriptMeasuredRules Require Generic Ports Stronger Classifier.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptSourceTypingCases Require Grade.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptShiftInduction Require Emit.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).

Definition list0 (product:bool) (p q b:term):=if product then [p;q] else [p;q;b].
Definition side_l(product:bool)(v:env):=if product then v 6 else v 8.
Definition side_r(product:bool)(v:env):=if product then v 7 else v 9.
Definition type_of(product:bool)(v:env):=if product then U(v 11) else v 6.
Record physical G W R lo product (v:env) p q b:=Physical {
 domain_tree:derives G(row W R Tree[p;ej(v 0)(v 1)(v 4)(v 5)(U(v 10))]);
 domains:derives G(Joint.sides lo p(v 0)(v 1)(v 4)(v 5)(U(v 10)));
 bodies:derives G(Joint.sides lo q(v 3)(ext(v 1)(v 4))(side_l product v)(side_r product v)(type_of product v));
 family_tree:if product then unit else derives G(row W R Tree[b;tj(v 3)(ext(v 1)(v 4))(v 6)(U(v 11))])
}.
Lemma extract G W R lo out product a g k p q b
 (v:=Fields.regs product a g k)(op:=Fields.op product)(ps:=list0 product p q b)
 (fund:derives G(Ports.ticket W R lo out op a ps)):physical G W R lo product v p q b.
Proof.
 destruct product;constructor.
 all: first[exact tt|
  exact(and_left _ _ _(Ports.child G W R lo out op a ps 0 eq_refl ltac:(unfold ps,list0;cbn;lia)fund))|
  exact(Ports.sides G W R lo out op a ps 0 _ _ _ _ _ eq_refl ltac:(unfold ps,list0;cbn;lia) eq_refl fund)|
  exact(Ports.sides G W R lo out op a ps 1 _ _ _ _ _ eq_refl ltac:(unfold ps,list0;cbn;lia) eq_refl fund)|
  exact(and_left _ _ _(Ports.child G W R lo out op a ps 2 eq_refl ltac:(unfold ps,list0;cbn;lia)fund))].
Qed.

Definition use product:=forall G W R lo out a g k p q b S,
 let v:=Fields.regs product a g k in
 let op:=Fields.op product in let ps:=list0 product p q b in
 let c:=RuleGraph.digit op a ps in
 derives G(model W R(Succ W))->derives G(model(it 512 lo)S(Succ(it 512 lo)))->
 derives G(RuleGraph.guard W R op a)->le G W lo->le G c W->le G(it 8140 lo)out->
 Guards.source G(it 512 lo)S v->Workspace.small G v(it 512 lo)->
 physical G W R lo product v p q b->
 derives G(PacketSchedule.packet Classifier.joint out c(Finish.judgment product v)).

Lemma ranks G W R a (guard:derives G(RuleGraph.guard W R RuleGraph.lambda_eq a)):
 (le G(a 11)W * le G(a 12)W)%type.
Proof.
 unfold RuleGraph.guard in guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_lambda_equality make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guard;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard.
 split;match goal with |-derives _ (Le ?val _) =>
 let h:=fresh in assert(h:derives G(row W R Natural[_;val])) by
   (let rec pull H:=first[exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H)in pull t]in pull guard);
 exact(Workspace.field _ _ _ _ _ 1 h)end.
Qed.
Lemma use_at G W R lo out product a g k p q b S
 (v:=Fields.regs product a g k)(op:=Fields.op product)(ps:=list0 product p q b)
 (c:=RuleGraph.digit op a ps)(handler:use product)(len:length ps=length(RuleGraph.kids op a))
 (M:derives G(model W R(Succ W)))(mid:derives G(model(it 512 lo)S(Succ(it 512 lo))))
 (node:derives G(row W R Tree[c;RuleGraph.label op a]))
 (guard:derives G(RuleGraph.guard W R op a))(facts:Guards.source G(it 512 lo)S v)
 (bill:derives G(Assembler.ticket(length(RuleGraph.kids op a))8140 Classifier.joint W R out(codes ps)(RuleGraph.kids op a)lo)):
 derives G(PacketSchedule.packet Classifier.joint out c(RuleGraph.label op a)).
Proof.
 pose(inc:=and_left _ _ _ bill).
 pose(raised:=transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 512 G lo)).
 pose(old:=Carriers.guards _ _ _ _ _ _ _ M mid raised guard).
unfold op at 1; rewrite <-(Fields.label product a g k).
 apply(handler G W R lo out a g k p q b S M mid guard inc(Workspace.field _ _ _ _ _ 0 node)
  (and_left _ _ _(and_right _ _ _ bill))facts(Fields.bounded _ _ _ _ _ _ _ old facts)).
 apply(extract G W R lo out product a g k p q b);exact(Stronger.forget _ _ _ _ _ _ _ _ len node(Wide.narrow _ _ _ _ _ _ _ _ _ bill)).
Qed.

Theorem product (build:use true):Wide.at_rule Classifier.joint RuleGraph.product_eq.
Proof.
 intros G W R lo out a [|p [|q [|s ps]]] len raw node guard bill;try discriminate.
 eapply(Supply.open_one Supply.raw G(it 512 lo)Zero Zero);intros J f mf S fee mid.
 rewrite ArithmeticTermTowerBounds.iterate_rename in mid.
 rewrite PacketSchedule.packet_ren,Emit.digit_ren,CutClause.label_ren.
 pose proof(mf _ raw)as src;rewrite model_rename in src.
 pose proof(mf _ node)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite Emit.digit_ren,CutClause.label_ren in tr.
 pose proof(mf _ guard)as gd;rewrite Generic.guards in gd.
 pose proof(mf _ bill)as tk;rewrite Assembler.ticket_ren,CutClause.kids_ren,ArithmeticTypedSourceApplicationRules.codes_rename in tk.
 pose(inc:=mf _ (and_left _ _ _ bill)).
 pose(up:=transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 512 J(rn f lo))).
 pose(newguard:=Carriers.guards _ _ _ _ _ _ _ src mid up gd).
 exact(use_at J (rn f W)(rn f R)(rn f lo)(rn f out) true (act f a)(rn f(a 13))(rn f(a 12))(rn f p)(rn f q)Zero S
   build eq_refl src mid tr gd(Fields.product_source _ _ _ _ newguard)tk).
Qed.

Theorem lambda (build:use false):Wide.at_rule Classifier.joint RuleGraph.lambda_eq.
Proof.
 intros G W R lo out a [|p [|q [|b [|s ps]]]] len raw node guard bill;try discriminate.
 destruct(ranks _ _ _ _ guard)as [i j]. pose(inc:=and_left _ _ _ bill).
 eapply(Grade.choose G lo(a 11)(a 12)_ (transitive _ _ _ _ i inc)(transitive _ _ _ _ j inc)).
 intros J f mf S k g mid mx num.
 rewrite PacketSchedule.packet_ren,Emit.digit_ren,CutClause.label_ren.
 pose proof(mf _ raw)as src;rewrite model_rename in src.
 pose proof(mf _ node)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite Emit.digit_ren,CutClause.label_ren in tr.
 pose proof(mf _ guard)as gd;rewrite Generic.guards in gd.
 pose proof(mf _ bill)as tk;rewrite Assembler.ticket_ren,CutClause.kids_ren,ArithmeticTypedSourceApplicationRules.codes_rename in tk.
 pose(up:=transitive _ _ _ _ (mf _ inc)(ArithmeticTermTowerBounds.increasing 512 J(rn f lo))).
 pose(newguard:=Carriers.guards _ _ _ _ _ _ _ src mid up gd).
 exact(use_at J(rn f W)(rn f R)(rn f lo)(rn f out)false(act f a)g k(rn f p)(rn f q)(rn f b)S
   build eq_refl src mid tr gd(Fields.lambda_source _ _ _ _ g k newguard num mx)tk).
Qed.
Print Assumptions product.
Print Assumptions lambda.
