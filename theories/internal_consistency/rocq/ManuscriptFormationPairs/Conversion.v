(** Regularity for the physical conversion slot. A reflexive equality
    supplies its measured right endpoint from its literal typing premise. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Side Reserve Tiles Staged.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticIteratedEnvironmentBounds
 ArithmeticModelCarrier ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation sort g:=(unary TSort g).
Definition storage W:=ArithmeticFiniteSetActions.capacity(Succ(Workspace.price W)).
Definition fee W:=ArithmeticScopeCarrier.scope_limit(storage W).
Lemma funded G W small out (src:le G W small)
 (room:le G(ArithmeticTermTowerBounds.iterate 2442 small)out):le G(fee W)out.
Proof.
 change(fee W)with(subst_term(fun _=>W)(fee(Var 0))).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros;exact src|].
 eapply transitive;[|exact room]. apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma premise G k a ps i : le G(nth i ps Zero)(RuleGraph.digit k a ps).
Proof.
 pose(first:=RuleStorage.component ps i G).
 pose(inside:=ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticPairDeductions.right_bound G(RuleGraph.key k a)(codes ps))).
 pose(outside:=ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticPairDeductions.right_bound G(RuleGraph.label k a)(pair_term(RuleGraph.key k a)(codes ps)))).
 exact(transitive _ _ _ _ first(transitive _ _ _ _ inside outside)).
Qed.
Lemma save G W R z j b c (raw:derives G(model W R(Succ W)))
 (typed:derives G(fact R(Succ W)Tree[b;j]))(height:le G b c)(space:le G(fee W)z):
 derives G(Side.saved z j c).
Proof.
 eapply(Tiles.open_tables G W(Workspace.price W)Zero);intros J f m S H K sb hb tabs.
 pose(w:=rn f W). pose(v:=rn f(Workspace.price W)).
 assert(wv:le J w v).
 { unfold w,v,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;apply ArithmeticTermTowerBounds.increasing. }
 pose(lim:=Staged.store_floor J v).
 pose(sr:=and_left _ _ _ tabs). pose(dm:=and_left _ _ _(and_right _ _ _ tabs)).
 pose proof(m _ raw)as old;rewrite model_rename in old.
 pose proof(m _ typed)as child;rewrite fact_rename in child.
 pose(copy:=ArithmeticModelCarrier.original_fact J w w(rn f R)S Tree[rn f b;rn f j](reflexive _ _)old sr child).
 pose(a:=fun i=>nth i[w;S;v;H]Zero).
 rewrite Side.moved. apply(Side.put _ _ _ _ (ArithmeticFiniteSetActions.capacity(Succ v))a).
 - pose proof(m _ space)as bill;unfold fee,storage,ArithmeticFiniteSetActions.capacity in bill|-*;
   cbn[rename_formula]in bill;rewrite ArithmeticScopeCarrier.scope_limit_rename in bill;exact bill.
 - intros [|[|[|[|i]]]] valid;try lia;cbn [a nth].
   + exact(transitive _ _ _ _ wv lim).
   + exact(transitive _ _ _ _ sb(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ wv)).
   + exact lim.
   + exact hb.
 - unfold Side.data;apply and_intro;[exact sr|apply and_intro;[exact dm|]].
   eapply MeasuredRow.put;[exact copy| |exact(m _ height)].
   eapply (Original.from_tree J w S v H);[exact sr|exact dm| |exact copy].
   change (le J(Workspace.price w)v). unfold v,w,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive.
Qed.
Theorem from_equality G z out (a:env) p q (growth:le G z out)
 (right:derives G(Side.saved z(tj(a 0)(a 1)(a 6)(sort(a 7)))q)):
 derives G(Reserve.typed out(a 0)(a 1)(a 6)(RuleGraph.digit RuleGraph.conversion a[p;q])).
Proof. exact(Side.classify _ _ _ _ _ _ _ _ _ growth(premise G _ a[p;q]1)right). Qed.
Definition reflexive_regs (a:env) i:=nth i[a 0;a 1;a 2;Zero;a 6;sort(a 7)]Zero.
Definition self_conversion (a:env) i:=match i with 5=>a 6|_=>a i end.
Theorem from_reflexivity G W R small out (a:env) p b
 (q:=RuleGraph.digit RuleGraph.reflexivity_rule(reflexive_regs a)[b])
 (raw:derives G(model W R(Succ W)))(child:derives G(fact R(Succ W)Tree[b;tj(a 0)(a 1)(a 6)(sort(a 7))]))
 (fit:le G W small)(room:le G(ArithmeticTermTowerBounds.iterate 2442 small)out):
 derives G(Reserve.typed out(a 0)(a 1)(a 6)(RuleGraph.digit RuleGraph.conversion(self_conversion a)[p;q])).
Proof.
 apply(from_equality _ out _ (self_conversion a) p q(reflexive _ _)).
 exact(save _ _ _ _ _ _ _ raw child(premise G _ (reflexive_regs a)[b]0)(funded _ _ _ _ fit room)).
Qed.
Print Assumptions from_equality.
Print Assumptions from_reflexivity.
