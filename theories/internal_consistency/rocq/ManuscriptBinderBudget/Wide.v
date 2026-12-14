(** Present an original rule to the joint induction at its literal child list
    and physical key, preserving the child packets and the parent allowance. *)
From ManuscriptMeasuredRules Require Import Generic.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From Stdlib Require Import List Lia.
From SourceInduction Require Assembler LiteralChildren PacketSchedule.
From ManuscriptFormationGraph Require RuleGraph CutClause CutWalk.
From ManuscriptTraceRegularity Require Children.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticTypedSourceApplicationRules
 ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticEquality ArithmeticTypedSourceTreeViews
 ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticClauseRenaming.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation tree W R c j := (fact R(Succ W)Tree[c;j]).
Definition at_rule P k := forall G W R lo out (a:env) ps,
 length ps=length(RuleGraph.kids k a) ->
 derives G(raw W R) -> derives G(tree W R(RuleGraph.digit k a ps)(RuleGraph.label k a)) ->
 derives G(RuleGraph.guard W R k a) ->
 derives G(Assembler.ticket(length(RuleGraph.kids k a))8140 P W R out(codes ps)(RuleGraph.kids k a)lo) ->
 derives G(PacketSchedule.packet P out(RuleGraph.digit k a ps)(RuleGraph.label k a)).

Theorem builder P k (perform:at_rule P k):Assembler.builder 8140 P(RuleGraph.cl k)(RuleGraph.shape k).
Proof.
 intros G W R c cs f lo out ev paid.
 pose(a:=fun i=>Var(f i)).
 pose proof(and_left _ _ _ ev)as src. change(derives G(rename_formula f(raw W R)))in src;rewrite model_rename in src.
 pose proof(and_left _ _ _(and_right _ _ _ ev))as eq.
 change(derives G(Eq(rn f(pair_term(judgment(RuleGraph.shape k))(pair_term(rule_code(RuleGraph.shape k))cs)))(rn f c)))in eq.
 rewrite !ArithmeticCallSyntax.pair_rename,Generic.labels,Generic.keys in eq.
 pose proof(and_left _ _ _(and_right _ _ _(and_right _ _ _ ev)))as node.
 change(derives G(rename_formula f(tree W R c(judgment(RuleGraph.shape k)))))in node.
 rewrite fact_rename in node;cbn [map]in node;rewrite Generic.labels in node.
 pose proof(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ev))))as kids.
 change(derives G(rename_formula f(LiteralChildren.children W R cs(subgoals(RuleGraph.shape k)))))in kids.
 rewrite LiteralChildren.children_ren,Generic.children in kids.
 pose proof(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ev)))))as gd.
 change(derives G(rename_formula f(ArithmeticClauseInvariant.values(ArithmeticHornInstanceSyntax.predicate R(Succ W))
  (ArithmeticHornProofs.premises(RuleGraph.cl k)))))in gd.
 rewrite <-Generic.initial,Generic.guards in gd. rewrite Generic.children in paid. rewrite Generic.labels.
 eapply(TagInductionChildren.open_list _ G(rn f W)(rn f R)(rn f cs)(RuleGraph.kids k a)_ (length_kids k a)src kids).
 intros J g m ps len order trees;rewrite PacketSchedule.packet_ren,CutClause.label_ren.
 pose proof(m _ eq)as root;cbn [rename_formula]in root;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.label_ren,CutClause.key_ren in root.
 assert(ec:derives J(Eq(RuleGraph.digit k(act g a)ps)(rn g(rn f c)))).
 { eapply transitivity;[|exact root]. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact order]. }
 pose proof(m _ node)as origin;rewrite fact_rename in origin;cbn[map]in origin;rewrite CutClause.label_ren in origin.
 pose proof(m _ src)as old;rewrite model_rename in old.
 pose proof(m _ paid)as bill;rewrite Assembler.ticket_ren,CutClause.kids_ren in bill.
 eapply Children.packet_key;[exact ec|]. apply(perform J (rn g(rn f W))(rn g(rn f R))(rn g lo)(rn g out)(act g a)ps).
 - now rewrite length_kids.
 - exact old.
 - eapply two_equal;[exact(symmetry _ _ _ ec)|apply eq_reflexivity|exact origin].
 - rewrite <-Generic.guards;apply m,gd.
 - rewrite length_kids. apply and_intro;[exact(and_left _ _ _ bill)|]. apply and_intro;[exact(and_left _ _ _(and_right _ _ _ bill))|].
   exact(Children.slots_key _ _ _ _ _ _ _ _ _ (symmetry _ _ _ order)(and_right _ _ _(and_right _ _ _ bill))).
Qed.
Print Assumptions builder.
Lemma narrow n P G W R out cs js lo
 (wide:derives G(Assembler.ticket n 8140 P W R out cs js lo)):
 derives G(Assembler.ticket n 2442 P W R out cs js lo).
Proof.
 apply and_intro;[exact(and_left _ _ _ wide)|]. apply and_intro;[|exact(and_right _ _ _(and_right _ _ _ wide))].
 eapply ArithmeticOrderDeductions.transitive;[|exact(and_left _ _ _(and_right _ _ _ wide))].
 exact(ArithmeticTermTowerBounds.height_monotone 2442 8140 ltac:(apply PeanoNat.Nat.leb_le;reflexivity) G lo).
Qed.
Print Assumptions narrow.
