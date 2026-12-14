(** Physical literal nodes and their strict accepted children, with an
    eliminator for a typing of a fixed subject at any classifier. *)
From SourceInduction Require Export PacketRows.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagPackets TagInductionChildren TagInductionRules TagInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation U:=(unary TSort).
Definition observed W j d D t:=BEx W(Eq(shift_term j)(tj(shift_term d)(shift_term D)(shift_term t)(Var 0))).
Lemma observed_sub W j d D t s:subst_formula s(observed W j d D t)=observed(sub s W)(sub s j)(sub s d)(sub s D)(sub s t).
Proof. unfold observed,BEx;cbn[subst_formula];change (subst_term (lift_subst s)(tj(shift_term d)(shift_term D)(shift_term t)(Var 0))) with
 (tj(sub(lift_subst s)(shift_term d))(sub(lift_subst s)(shift_term D))(sub(lift_subst s)(shift_term t))(Var 0));rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma intro_obs G W R c d D t T d' D' t' (src:derives G(fact R(Succ W) Tree[c;tj d D t T]))
 (hd:derives G(Eq d d'))(hD:derives G(Eq D D'))(ht:derives G(Eq t t')):
 derives G(observed W (tj d D t T) d' D' t').
Proof. apply (ex_intro _ _ T);unfold inst;cbn [subst_formula];rewrite !instantiate_shift_term.
 apply and_intro;[PacketRows.in_label src|]. change (derives G(Eq(tj d D t T)(tj
 (sub(replace_zero T)(shift_term d'))(sub(replace_zero T)(shift_term D'))(sub(replace_zero T)(shift_term t')) T))).
 rewrite !instantiate_shift_term. apply ArithmeticTypedSourceApplicationRules.tj_equal;first[assumption|apply eq_reflexivity].
Qed.
Lemma opening G W j d D t Z
 (use:forall J f,extends G J f->forall T, derives J(Eq(rn f j)(tj(rn f d)(rn f D)(rn f t)T))->derives J(rename_formula f Z)):
 derives G(Imp(observed W j d D t)Z).
Proof. apply imp_intro. eapply ex_elim;[apply here|].
 match goal with |-derives (?F::?L) _=>apply(use _ Datatypes.S (fun X P=>under_binder (observed W j d D t::G) F X (under _ _ _ P)) (Var 0));exact(and_right _ _ _ (here L F)) end.
Qed.
Definition formula_of G W H c t m (r:RuleStorage.ready G W H c t m):derives G(TagPackets.ready_formula W H c t m).
Proof. destruct r as [p x y];apply and_intro;[exact p|apply and_intro;assumption]. Qed.
Definition evidence_of G W H c t m (r:derives G(TagPackets.ready_formula W H c t m)):RuleStorage.ready G W H c t m.
Proof. apply RuleStorage.state;[exact(and_left _ _ _ r)|exact(and_left _ _ _ (and_right _ _ _ r))|exact(and_right _ _ _ (and_right _ _ _ r))]. Qed.
Lemma at_code G W H c c' t m (same:derives G(Eq c c'))(r:derives G(TagPackets.ready_formula W H c t m)):
 derives G(TagPackets.ready_formula W H c' t m).
Proof. pose proof(eq_subst G c c' (TagPackets.ready_formula (shift_term W)(shift_term H)(Var 0)(shift_term t)(shift_term m)))as cast.
 unfold inst in cast;rewrite !TagPackets.formula_sub,!instantiate_shift_term in cast;exact(cast same r).
Qed.
Lemma at_subject G W H c t t' m (same:derives G(Eq t t'))(r:derives G(TagPackets.ready_formula W H c t m)):
 derives G(TagPackets.ready_formula W H c t' m).
Proof. pose proof(eq_subst G t t' (TagPackets.ready_formula (shift_term W)(shift_term H)(shift_term c)(Var 0)(shift_term m)))as cast.
 unfold inst in cast;rewrite !TagPackets.formula_sub,!instantiate_shift_term in cast;exact(cast same r).
Qed.
Lemma open_node G W R c cs k j params js Z (arity:length params=SubjectTags.fields k)(count:length js=SubjectTags.kids k)
 (md:derives G(model W R(Succ W)))(root:derives G(Eq(pair_term j(pair_term(pair_term(nc(SubjectTags.number k))(codes params))cs))c))
 (src:derives G(fact R(Succ W)Tree[c;j]))(ls:derives G(fact R(Succ W)Children[cs;codes js]))
 (use:forall J f,extends G J f->forall ps:list term,let a:=TagInduction.registers(rn f j)(map(rn f)params)ps in
 derives J(Eq(SubjectTags.node k a)(rn f c))->derives J(Le(SubjectTags.node k a)(rn f W))->
 (forall i,i<SubjectTags.kids k->derives J(Le(Succ(nth i ps Zero))(rn f c)))->
 (forall i,i<SubjectTags.kids k->derives J(fact(rn f R)(Succ(rn f W))Tree[nth i ps Zero;rn f(nth i js Zero)]))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TagInductionChildren.open_list _ _ _ _ _ _ _ count md ls). intros J f mf ps size eqps trees.
 pose(a:=TagInduction.registers (rn f j)(map(rn f)params)ps).
 assert (width:length(map(rn f)params)=SubjectTags.fields k) by now rewrite length_map.
 pose proof(mf _ root)as rt;cbn[rename_formula]in rt;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in rt.
 assert(key:rn f(nc(SubjectTags.number k))=nc(SubjectTags.number k)) by (destruct k;reflexivity). rewrite key in rt.
 assert (same:derives J(Eq(SubjectTags.node k a)(rn f c))).
 { unfold a;rewrite TagInduction.literal_node by assumption;eapply ArithmeticEquality.transitivity;[|exact rt].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eqps]]. }
 apply(use J f mf ps same);[eapply left_equality;[apply symmetry;exact same|exact(mf _ (OriginalPackets.within _ _ _ _ _ 0 src))]| |exact trees].
 intros i hi;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,RuleStorage.component|].
 eapply right_equality;[exact same|]. unfold a;rewrite TagInduction.literal_node by assumption.
 eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Print Assumptions open_node.
