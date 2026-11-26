(** Every response on a retained physical node follows from the node's
    incoming unary source facts. No further typing assumption is used
    for the recursive graph edge of a leaf, product, lambda or application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticUniformStampObservers
 ArithmeticUniformRankedNodes ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStructural ArithmeticUniformSweepSite
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyApplicationView ArithmeticFusedOccurrenceCopySweepRows ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyStructural.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation kind:=ArithmeticFusedOccurrenceCopyHead.kind. Local Abbreviation requested:=ArithmeticFusedOccurrenceCopyRoot.requested.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation shape0:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest. Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepStructural.frame.
Local Abbreviation deco:=ArithmeticFusedOccurrenceCopyMotive.decorated. Local Abbreviation responds:=ArithmeticFusedOccurrenceCopyRequests.responds.
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers. Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local.
Local Abbreviation number:=ArithmeticTreeCodes.tag_number. Local Abbreviation one:=(Succ Zero).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition different G b tag x (ne:number tag<>number(kind b)):derives G(Not(shape b (unary tag x))).
Proof.
 apply imp_intro;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
 match goal with |-derives (?P::?J) _=>assert (H:derives(P::J)(Eq(unary tag(rn(fun i=>2+i)x))(binary(kind b)(Var 1)(Var 0)))) by (rewrite <-ArithmeticArgumentPruning.unary_rename;apply here) end.
 eapply ArithmeticTreeDeductions.unary_distinct;[exact ne|exact H].
Qed.
Definition no_read G b p n tag x l i j (ne:number tag<>number(kind b)):derives G(requested b p n (unary tag x)l i j).
Proof. apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (different G b tag x ne)|apply here]. Defined.
Definition no_edge G Q b p n t l tag x a (ne:number tag<>number(kind b)):derives G(responds Q b p n t l (unary tag x)a).
Proof. apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i j mv I J ask;rewrite ArithmeticArgumentPruning.unary_rename;apply no_read;exact ne. Defined.
Definition no_local G Q p n tag x l (napp:number tag<>number TApp)(nlam:number tag<>number TLam):derives G(local Q p n (unary tag x)l).
Proof.
 apply and_intro;[apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (different G false tag x napp)|apply here]|apply no_edge;assumption].
Defined.
Definition single G B Q bit p q d binder old s u x y l r h j i v
 (S:site G(deco B Q)p q d(shape0 binder old)s u)(F:frame G p binder old s d x y l r h j)
 (read:derives G(requested bit(pars p)(s 1)(source(shape0 binder old)s)(stamp(shape0 binder old)s)i v)):
 derives G(requested bit(pars p)(s 1)(source(dest binder old)(out binder s d x y l r h j))(stamp(dest binder old)(out binder s d x y l r h j))i v).
Proof.
 pose (M:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 S)).
 destruct binder.
 - destruct old.
   + destruct bit;[|apply no_read;discriminate].
     apply imp_intro,under;eapply (ArithmeticFusedOccurrenceCopyInterface.sweep G (pars p)p (s 1)(s 1) _ _ _ _ i v);
     [get M|exact M|eapply imp_elim;[exact read|eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply eq_reflexivity]|exact (ArithmeticFusedOccurrenceCopySweepRows.retain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S F)].
   + destruct bit;apply no_read;discriminate.
 - destruct bit;[apply no_read;discriminate|];apply imp_intro,under.
   eapply (ArithmeticFusedOccurrenceCopyApplicationView.retain G (pars p)p q (s 1)i v (deco B Q)d old s u x y l r h j);
   [get M|eapply imp_elim;[exact read|eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply eq_reflexivity]|exact S|exact F].
Qed.
Theorem retain G B Q p q d binder old s u x y l r h j
 (S:site G(deco B Q)p q d(shape0 binder old)s u)(F:frame G p binder old s d x y l r h j):
 derives G(answers Q p(s 1)(source(shape0 binder old)s)(stamp(shape0 binder old)s)
 (source(dest binder old)(out binder s d x y l r h j))(stamp(dest binder old)(out binder s d x y l r h j))).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i v mv I V ask.
   pose (S0:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ mv S).
   pose (F0:=ArithmeticUniformSweepStructural.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv F).
   pose (L:=ArithmeticFusedOccurrenceCopyMotive.start _ _ _ _ _ _ _ _ _ S0).
   rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in ask|-*.
   change (derives K(requested true(pars(ren f p))((ren f s)1)
     (source(dest binder old)(out binder (ren f s)(rn f d)(rn f x)(rn f y)(rn f l)(rn f r)(rn f h)(rn f j)))
     (stamp(dest binder old)(out binder (ren f s)(rn f d)(rn f x)(rn f y)(rn f l)(rn f r)(rn f h)(rn f j)))i v)).
   eapply single;[exact S0|exact F0|].
   eapply ArithmeticFusedOccurrenceCopyRequests.use;[eapply and_right;exact L|exact I|exact V|exact ask].
Qed.
End ArithmeticFusedOccurrenceCopyStructural.
Print Assumptions ArithmeticFusedOccurrenceCopyStructural.retain.
