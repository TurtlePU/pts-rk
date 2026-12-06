From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticNaturalFunctionality ArithmeticNumericFiniteModel.
From ManuscriptFundedStructural Require Stage Envelope Batch Visible.
From ManuscriptFundedImages Require Image Packet.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFormationGraph Require CutFrames CutPlan CutBranches RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Inductive clause:=convert|refl|sym|trans|convert_eq.
Definition tag k:=match k with convert=>RuleGraph.conversion|refl=>RuleGraph.reflexivity_rule|sym=>RuleGraph.symmetry
 |trans=>RuleGraph.transitivity_rule|convert_eq=>RuleGraph.conversion_eq end.
Definition arity k:=match k with refl=>2|convert|sym=>3|trans|convert_eq=>4 end.
Definition field (a:env) i:=a(4+i).
Ltac normalize_guard:=unfold RuleGraph.guard;
 cbn [tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_conversion ArithmeticCheckerRules.rule_reflexivity
 ArithmeticCheckerRules.rule_symmetry ArithmeticCheckerRules.rule_transitivity ArithmeticCheckerRules.rule_equality_conversion
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term].
Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in take r].
Lemma old G k W R a (gd:derives G(RuleGraph.guard W R(tag k)a)):
 (derives G(fact R(Succ W)Natural[a 0;a 2])*
  (forall i,i<arity k->derives G(fact R(Succ W)Scope[a 2;field a i])))%type.
Proof.
 destruct k;revert gd;normalize_guard;intro g;split;try solve[take g];
 intros [|[|[|[|i]]]] hi;cbn[arity]in hi;try lia;unfold field;cbn;take g.
Qed.
Lemma source G k mode e w a y (syn:derives G(CutFrames.syntax mode e w(RuleGraph.label(tag k)a)y)):
 (derives G(Eq(a 0)(w 0))*derives G(Eq(a 1)(w 1)))%type.
Proof.
 destruct k;first[pose(r:=Visible.typed _ _ _ _ _ _ _ _ _ syn)|pose(r:=Visible.signed _ _ _ _ _ _ _ _ _ _ syn)];
 exact(and_left _ _ _ r,and_left _ _ _(and_right _ _ _ r)).
Qed.
Definition fresh k (w a ys:env)m:env:=fun i=>match i with
 |0=>w 2|1=>w 3|2=>m|3=>Zero|S(S(S(S j)))=>if Nat.ltb j(arity k) then ys j else
 match k,j with convert,3=>a 7|convert,4=>a 8|convert_eq,4=>a 8|convert_eq,5=>a 9|_,_=>Zero end end.
Definition visit k:=forall G mode e v s a ps n g tape w m Z h ys,Stage.data G(tag k)mode e v s a ps n g tape w m->
 (forall i,i<arity k->derives G(Batch.cell mode e w m(field a i)(ys i)))->
 derives G(Eq(Succ h)s)->Envelope.consume G(tag k)mode e v s a ps Z->derives G Z.
Theorem run k (accept:visit k):Stage.local(tag k).
Proof.
 intros G mode e v s a ps n g tape w m Z h D pred use.
 destruct(old G k _ _ a(Stage.guard D))as [num scopes].
 pose(depth:=two_equal _ _ _ _ _ _ _ _ (fst(source _ _ _ _ _ _ _(Stage.syntax D)))(eq_reflexivity _ _)num).
 pose(d:=Stage.decoded D _ depth).
 pose(same:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ (Stage.dest D)(Depth.current d)(Stage.num D)).
 eapply(Batch.take(arity k)G mode e w(Depth.target mode w n(a 2))(field a)Z).
 - intros i hi;exact(Image.select _ _ _ _ _ _ _ _ _ _ (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.roots D)(Stage.history D)depth(scopes i hi)).
 - intros J f mv0 ys written.
   apply(accept _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f h)ys(Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D)).
   + intros i hi;pose(row:=written i hi);exact(and_intro _ _ _ (and_left _ _ _ row)(and_intro _ _ _
     (and_left _ _ _(and_right _ _ _ row))(two_equal _ _ _ _ _ _ _ _ (mv0 _ same)(eq_reflexivity _ _)(and_right _ _ _(and_right _ _ _ row))))).
   + exact(mv0 _ pred).
   + exact(Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv0 use).
Qed.
Print Assumptions run.
