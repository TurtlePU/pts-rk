(** Match the supplied subject tagger to the literal original node. Every
    raw child is read from the same physical list used by the tagger. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptComparisonNodes Require NodeView ClauseView.
From ManuscriptSourceSix Require SignedChildren TaggerView.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage TagPackets.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticClauseRenaming ArithmeticDigitSubstitution ArithmeticFormulaActions
 ArithmeticHornProofs ArithmeticHornInstanceSyntax ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Definition parameters k (a:nat->term):=match k with
 |SubjectTags.sort_case|SubjectTags.variable_case=>[a 0;a 1;a 4]
 |SubjectTags.product_case=>[a 0;a 1;a 4;a 5;a 6;a 7]
 |SubjectTags.lambda_case=>[a 0;a 1;a 4;a 5;a 6;a 7;a 8]
 |SubjectTags.application_case|SubjectTags.conversion_case=>[a 0;a 1;a 4;a 5;a 6;a 7] end.
Lemma rule_key k a:ClauseView.key k a=pair_term(nc(SubjectTags.number k))(codes(parameters k a)).
Proof. destruct k;reflexivity. Qed.
Definition proofs k (b:nat->term):=map b(seq(S(SubjectTags.fields k))(SubjectTags.kids k)).
Lemma lengths k a b:length(proofs k b)=length(ClauseView.subjudgments k a).
Proof. destruct k;reflexivity. Qed.
Lemma params_length k a:length(parameters k a)=SubjectTags.fields k.
Proof. destruct k;reflexivity. Qed.
Lemma node_ren k a cs f:rn f(NodeView.node k a cs)=NodeView.node k(act f a)(rn f cs).
Proof. unfold NodeView.node,ClauseView.judgment_of,ClauseView.key;rewrite !ArithmeticCallSyntax.pair_rename,!ArithmeticDigitSubstitution.rename_subst_term;reflexivity. Qed.
Lemma subgoals_ren k a f:map(rn f)(ClauseView.subjudgments k a)=ClauseView.subjudgments k(act f a).
Proof. unfold ClauseView.subjudgments;rewrite map_map;apply map_ext;intro x;apply ArithmeticDigitSubstitution.rename_subst_term. Qed.
Lemma guards_ren W O cl a f:rename_formula f(FormationSites.premises W O cl a)=
 FormationSites.premises(rn f W)(rn f O)cl(act f a).
Proof. unfold FormationSites.premises;generalize(ArithmeticHornProofs.premises cl).
 intro xs;induction xs as [|t ts ih];[reflexivity|].
 cbn[map ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas rename_formula];
 rewrite ArithmeticClauseRenaming.renamed_instance,ArithmeticHornInstanceSyntax.predicate_rename,
 ArithmeticDigitSubstitution.rename_subst_term;f_equal;exact ih.
Qed.

Theorem at_clause G W R V H k a c cs x l Z
 (model:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model V H))
 (raw:derives G(Eq(NodeView.node k a cs)c))
 (children:derives G(fact R(Succ W)Children[cs;codes(ClauseView.subjudgments k a)]))
 (tag:derives G(SubjectTags.row V H c x l))
 (use:forall J f b,mv G J f ->
   derives J(Eq(SubjectTags.node k b)(rn f c)) ->
   derives J(Eq(NodeView.node k(act f a)(codes(proofs k b)))(rn f c)) ->
   derives J(Eq(SubjectTags.data k b)(rn f x)) -> derives J(Eq(SubjectTags.marks k b)(rn f l)) ->
   (forall i,i<SubjectTags.fields k ->
    derives J(Eq(b(1+i))(nth i(parameters k(act f a))Zero))) ->
   (forall i,i<SubjectTags.kids k ->
    derives J(fact(rn f R)(Succ(rn f W))Tree[b(S(SubjectTags.fields k)+i);nth i(ClauseView.subjudgments k(act f a))Zero])) ->
   TaggerView.child_rows J(rn f V)(rn f H)k b -> derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply TaggerView.actual;[exact tags|exact tag|].
 intros t J f b m parent full marks kidtags.
 pose proof(m _ raw)as shape;cbn[rename_formula]in shape;rewrite node_ren in shape.
 pose(same:=ArithmeticEquality.transitivity _ _ _ _ parent(symmetry _ _ _ shape)).
 pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _ same).
 pose(keys:=ArithmeticPairDeductions.first _ _ _ _ _ tail).
 rewrite rule_key in keys.
 pose(id:=ArithmeticPairDeductions.first _ _ _ _ _ keys).
 destruct (Nat.eq_dec(SubjectTags.number t)(SubjectTags.number k))as [equal|diff].
 2:{ apply false_elim;eapply(TaggerView.different J (encode_nat(SubjectTags.number t))(encode_nat(SubjectTags.number k)));[|exact id].
     destruct t,k;first[congruence|discriminate]. }
 assert(t=k)by(destruct t,k;first[reflexivity|discriminate]);subst t.
 pose(params:=ArithmeticPairDeductions.second _ _ _ _ _ keys).
 pose(forest:=ArithmeticPairDeductions.second _ _ _ _ _ tail).
 pose proof(m _ children)as kids;rewrite fact_rename in kids;cbn[map]in kids;
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename,subgoals_ren in kids.
 pose(kidrow:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ forest)(eq_reflexivity _ _)kids).
 pose proof(m _ model)as old;rewrite model_rename in old.
 assert(literal:derives J(Eq(NodeView.node k(act f a)(codes(proofs k b)))(rn f c))).
 { eapply ArithmeticEquality.transitivity;[|exact shape]. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact forest]. }
 apply(use J f b m parent literal full marks).
 - intros i within. pose proof(SignedChildren.field J i (map b(seq 1(SubjectTags.fields k)))(parameters k(act f a))
    ltac:(rewrite length_map,length_seq;exact within) ltac:(rewrite length_map,length_seq,params_length;reflexivity) params)as E.
   rewrite RuleStorage.slot in E by exact within;exact E.
 - intros i within.
   pose proof(SignedChildren.physical J (rn f W)(rn f R)(proofs k b)(ClauseView.subjudgments k(act f a))i(lengths _ _ _)
     ltac:(rewrite <-(lengths k(act f a)b);unfold proofs;rewrite length_map,length_seq;exact within)old kidrow)as row.
   unfold proofs in row;rewrite RuleStorage.slot in row by exact within;exact row.
 - exact kidtags.
Qed.
Print Assumptions at_clause.
