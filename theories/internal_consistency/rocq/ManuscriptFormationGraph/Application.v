(** Expose the original operand and the measured family selected by the
    operator's regularity induction hypothesis. The cut price is paid by
    the application code, even when the chosen family proof exceeds it. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredRow Children ProductRows ProductGeneration.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticSourceModelWitnesses ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
Definition goals d D A B f u:=[tj d D f(pi A B);tj d D u A].
Theorem site G W R j r cs c d D A B t u Z (raw:derives G(model W R(Succ W)))
 (root:derives G(Eq(pair_term j(pair_term r cs))c))
 (ls:derives G(rr W R Children[cs;codes(goals d D A B t u)]))
 (use:forall J f p q,mv G J f->
  derives J(Eq(pair_term(rn f j)(pair_term(rn f r)(codes[p;q])))(rn f c))->
  derives J(rr(rn f W)(rn f R)Tree[p;tj(rn f d)(rn f D)(rn f t)(pi(rn f A)(rn f B))])->
  derives J(rr(rn f W)(rn f R)Tree[q;tj(rn f d)(rn f D)(rn f u)(rn f A)])->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TagInductionChildren.open_list 2 G W R cs (goals d D A B t u) Z eq_refl raw ls).
 intros J f m ps len eqps csrows;destruct ps as [|p [|q [|s ps]]];cbn[goals length]in len;try discriminate.
 pose proof(m _ root)as orig;cbn[rename_formula]in orig;rewrite !ArithmeticCallSyntax.pair_rename in orig.
 apply(use J f p q m).
 - eapply ArithmeticEquality.transitivity;[|exact orig];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eqps].
 - pose proof(csrows 0 ltac:(cbn;lia))as row;cbn[goals nth]in row;
   rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in row;exact row.
 - pose proof(csrows 1 ltac:(cbn;lia))as row;cbn[goals nth]in row;rewrite ArithmeticTypedSourceTreeViews.tj_rename in row;exact row.
Qed.
Definition env_for Q S V H d D A B p i:=nth i[Q;S;V;H;d;D;A;B;p]Zero.
Theorem family G Q S V H d D A B p g (raw:derives G(model Q S(Succ Q)))(height:derives G(Depth.model V H))
 (op:derives G(MeasuredRow.pack Q S V H(tj d D(pi A B)(U g))p)):
 derives G(ProductRows.parts(env_for Q S V H d D A B p)).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ op);intros J f tree k m src dep cap;rewrite ProductRows.parts_ren.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in src.
 pose proof(m _ raw)as dst;rewrite model_rename in dst;pose proof(m _ height)as dim;rewrite Depth.model_ren in dim.
 eapply(ProductGeneration.from_tree J (act f(env_for Q S V H d D A B p)) tree (U(rn f g))k dst dim src dep cap).
Qed.
Lemma data_ren e w f:rename_formula f(ProductRows.data e w)=ProductRows.data(act f e)(act f w).
Proof. unfold ProductRows.data;cbn[ArithmeticClauseInvariant.formulas rename_formula];rewrite !fact_rename,!DepthView.below_ren;
 cbn[map rename_term];rewrite !ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename,
 !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma data_comp e w f l:ProductRows.data(act l(act f e))w=ProductRows.data(act(fun i=>l(f i))e)w.
Proof. unfold ProductRows.data,act;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Theorem cut_input G W R Q S V H d D A B g u p q j r c Z
 (old:derives G(model W R(Succ W)))(raw:derives G(model Q S(Succ Q)))(height:derives G(Depth.model V H))
 (depth_room:derives G(Le(Workspace.price W)V))
 (root:derives G(Eq(pair_term j(pair_term r(codes[p;q])))c))
 (op:derives G(MeasuredRow.pack Q S V H(tj d D(pi A B)(U g))p))
 (arg:derives G(rr W R Tree[q;tj d D u A]))
 (use:forall J f w h,mv G J f->
   derives J(ProductRows.data(act f(env_for Q S V H d D A B p))w)->
   derives J(Depth.tree(rn f V)(rn f H)(w 7)h)->
   derives J(Le(Succ h)(rn f p))->
   derives J(Depth.tree(rn f V)(rn f H)(rn f q)(rn f q))->
   derives J(Le(Recurrence.fee(rn f q)h)(rn f c))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(forms:=family _ _ _ _ _ _ _ _ _ _ _ raw height op).
 pose(arg_depth:=Original.from_tree _ _ _ _ _ _ _ old height depth_room arg).
 eapply(ProductRows.take _ _ _ forms);intros J f w m data.
 assert(b:derives J(DepthView.below(rn f V)(rn f H)(w 7)(rn f p))).
 { unfold ProductRows.data in data;cbn[ArithmeticClauseInvariant.formulas]in data;do 7 eapply and_right in data;exact(and_left _ _ _ data). }
 eapply(Children.open_below _ _ _ _ _ _ b);intros I l h move paid ht.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I (fun i=>l(f i))(act l w)h).
 - intros X a;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(move _ (m _ a)).
 - pose proof(move _ data)as x;rewrite data_ren,data_comp in x;exact x.
 - rewrite !ArithmeticEquality.rename_term_comp in ht;exact ht.
 - rewrite ArithmeticEquality.rename_term_comp in paid;exact paid.
 - pose proof(move _ (m _ arg_depth))as a;rewrite ArithmeticDomainSyntax.rename_formula_comp in a;
   unfold Depth.tree in a;rewrite DepthView.row_ren in a;exact a.
 - pose proof(move _ (m _ root))as eq0;rewrite ArithmeticDomainSyntax.rename_formula_comp in eq0;
   cbn[rename_formula]in eq0;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in eq0.
   eapply right_equality;[exact eq0|].
   eapply(Recurrence.two _ _ _ [rn (fun i=>l(f i))p;rn (fun i=>l(f i))q] 1 0 _ _ _ _ eq_refl eq_refl);[apply reflexive|].
   rewrite ArithmeticEquality.rename_term_comp in paid;apply ArithmeticCallBounds.forget_successor,paid.
Qed.
Print Assumptions site.
Print Assumptions family.
Print Assumptions cut_input.
