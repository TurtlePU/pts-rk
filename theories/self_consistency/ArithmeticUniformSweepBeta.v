(** After actual caller/callee degree comparison the contraction branch of
    the pass transports all ambient selections through the freshly opened
    lambda body and the actual repeated raw substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticUniformLexicalNodes ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticUniformSweepFamily ArithmeticUniformSweepStep ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepBetaSource ArithmeticUniformContractumRows ArithmeticUniformContractumSupply ArithmeticGuardedContractumAmbient ArithmeticTypedContractumDeclarations ArithmeticOffsetShiftEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweepBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepBetaSource.ArithmeticUniformSweepBetaSource.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation ambient:=ArithmeticGuardedContractumAmbient.all.
Local Abbreviation sel:=ArithmeticUniformLexicalNodes.sel.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation mvstep:=ArithmeticUniformSweepStep.step.
Definition outer (p s r:fs) d l:=ambient (worker p s r d) (own p) (guards p) (p 9) l.
Definition post (p s r:fs) d l h:=mvstep p d (s 1) (app s) (label s) (s 10) Zero (r 9) l h.
Lemma post_ren p s r d l h f:rename_formula f (post p s r d l h)=post (ren f p) (ren f s) (ren f r) (rn f d) (rn f l) (rn f h).
Proof. unfold post,app,label,app_stamp;rewrite ArithmeticUniformSweepStep.step_ren,binary_rename,!ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma all_ext s o z k B Q l (e:forall i,s i=z i) (a:forall i,o i=k i):ambient s o B Q l=ambient z k B Q l.
Proof. unfold ambient;rewrite (e 26),(e 0);f_equal;apply ArithmeticGuardedContractumAmbient.point_ext;intro i;unfold ren;first [rewrite e|rewrite a];reflexivity. Qed.
Lemma worker_ren p s r d f i:ren f (worker p s r d) i=worker (ren f p) (ren f s) (ren f r) (rn f d) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];first [reflexivity|apply ArithmeticUniformStampObservers.rank_ren|apply ArithmeticUniformStampObservers.guard_ren|apply ArithmeticOffsetShiftEnvelopes.limit_rename]. Qed.
Lemma own_ren p f i:ren f (own p) i=own (ren f p) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];first [reflexivity|apply ArithmeticUniformStampObservers.guard_ren|apply ArithmeticOffsetShiftEnvelopes.limit_rename]. Qed.
Lemma outer_move p s r d l f:ambient (ren f (worker p s r d)) (ren f (own p)) (guards (ren f p)) (rn f (p 9)) l=outer (ren f p) (ren f s) (ren f r) (rn f d) l.
Proof. apply all_ext;[apply worker_ren|apply own_ren]. Qed.
Lemma outer_ren p s r d l f:rename_formula f (outer p s r d l)=outer (ren f p) (ren f s) (ren f r) (rn f d) (rn f l).
Proof. unfold outer at 1;rewrite ArithmeticGuardedContractumAmbient.all_ren,ArithmeticUniformStampObservers.guard_ren;apply outer_move. Qed.
Lemma lhs_ren p old s d r f:rename_formula f (lhs p old s d r)=lhs (ren f p) old (ren f s) (rn f d) (ren f r).
Proof. unfold lhs,ArithmeticUniformSweepNodeFrame.left_step;rewrite ArithmeticUniformSweepStep.step_ren,binary_rename;destruct old;reflexivity. Qed.
Lemma rhs_ren p old s d r f:rename_formula f (rhs p old s d r)=rhs (ren f p) old (ren f s) (rn f d) (ren f r).
Proof. unfold rhs,ArithmeticUniformSweepNodeFrame.right_step;rewrite ArithmeticUniformSweepStep.step_ren;destruct old;reflexivity. Qed.
Lemma binder_ren p s d r f:rename_formula f (binder p s d r)=binder (ren f p) (ren f s) (rn f d) (ren f r).
Proof. apply ArithmeticUniformLambdaView.parts_ren. Qed.
Definition lift G p old s d r P K f (m:ext G K f) (F:frame G p old s d r P):frame K (ren f p) old (ren f s) (rn f d) (ren f r) (rp f P).
Proof.
 destruct F as [o fa tt prv paid raw co sc dst L R lam];constructor;first [destruct old;exact (m _ tt)|exact (m _ prv)|exact (m _ paid)|pose proof (m _ o) as q;rewrite ArithmeticUniformStampObservers.models_ren in q;exact q|pose proof (m _ fa) as q;rewrite ArithmeticUniformSweepFamily.ready_ren in q;exact q|pose proof (m _ raw) as q;rewrite ArithmeticCheckerFacts.model_rename in q;exact q|pose proof (m _ co) as q;rewrite ArithmeticCheckerFacts.fact_rename in q;exact q|pose proof (m _ sc) as q;rewrite ArithmeticCheckerFacts.fact_rename in q;exact q|pose proof (m _ dst) as q;rewrite ArithmeticCheckerFacts.fact_rename in q;exact q|pose proof (m _ L) as q;rewrite lhs_ren in q;exact q|pose proof (m _ R) as q;rewrite rhs_ren in q;exact q|pose proof (m _ lam) as q;rewrite binder_ren in q;exact q].
Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition selected G p old s d r a i v (M:derives G (models p)) (L:derives G (lhs p old s d r)) (R:derives G (rhs p old s d r)) (B:derives G (binder p s d r)) (A:derives G (outer p s r d a)) (I:derives G (Le i (rank p))) (V:derives G (Le v (rank p))) (N:derives G (Le i (s 1))) (O:derives G (sel p (s 1) i (app s) (label s) v)):derives G (sel p (s 1) i (r 9) a v).
Proof.
 assert (sm:derives G (ArithmeticSelectedStampProgram.model (guards p) (p 6) (Succ(limit(p 1))) (p 9))) by get M.
 pose proof (ArithmeticSelectedStampViews.application G (guards p) (p 9) (limit(p 1)) (p 6) (s 1) i (s 2) (s 3) (s 4) (s 5) (s 10) v sm O) as incoming.
 pose proof (ArithmeticUniformSweepStep.use G p (s 1) (s 2) (s 4) (binary TLam (r 2) (r 3)) (r 4) i v ltac:(get L) I V N (and_left _ _ _ incoming)) as fun_out.
 pose proof (ArithmeticUniformSweepStep.use G p (s 1) (s 3) (s 5) (r 6) (r 7) i v ltac:(get R) I V N (and_right _ _ _ incoming)) as arg_out.
 assert (bl:derives G (sel p (s 1) i (binary TLam (r 2) (r 3)) (binder_stamp (s 6) (r 14) (r 10) (r 11)) v)) by (eapply ArithmeticFactTransport.transport;[|exact fun_out];repeat split;first [apply eq_reflexivity|get B|exact tt]).
 pose proof (and_right _ _ _ (ArithmeticSelectedStampViews.binder G (guards p) (p 9) (limit(p 1)) (p 6) (s 1) i (r 2) (r 3) (r 10) (r 11) (s 6) (r 14) v true sm bl)) as body_out.
 eapply (ArithmeticTypedContractumDeclarations.choose G (worker p s r d) (own p) (guards p) (p 9) a i v A).
 apply and_intro;[apply zero|apply and_intro;[exact N|apply and_intro;[exact V|apply and_intro;assumption]]].
Qed.
Definition inherit G p old s d r a (M:derives G (models p)) (L:derives G (lhs p old s d r)) (R:derives G (rhs p old s d r)) (B:derives G (binder p s d r)) (A:derives G (outer p s r d a)):derives G (ArithmeticUniformSweepStep.carries p (s 1) (app s) (label s) (r 9) a).
Proof.
 apply ArithmeticUniformSweepStep.build;intros K f m i g I V N before.
 pose proof (m _ M) as mm;rewrite ArithmeticUniformStampObservers.models_ren in mm;pose proof (m _ L) as ll;rewrite lhs_ren in ll;pose proof (m _ R) as rr;rewrite rhs_ren in rr;pose proof (m _ B) as bb;rewrite binder_ren in bb;pose proof (m _ A) as aa;rewrite outer_ren in aa.
 unfold app,label,app_stamp in before;rewrite binary_rename,!ArithmeticCallSyntax.pair_rename in before;exact (selected K (ren f p) old (ren f s) (rn f d) (ren f r) (rn f a) i g mm ll rr bb aa I V N before).
Qed.
Theorem advance G p old s d r P X (F:frame G p old s d r P) (A:derives G (align s r))
 (go:forall K f C l h,ext G K f->derives K (cert (ren f (worker p s r d)) C l h)->derives K (post (ren f p) (ren f s) (ren f r) (rn f d) l h)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (contractum G p old s d r P X F A);intros K f C l h m cp fixed;eapply (go K f C l h m cp).
 pose proof (lift G p old s d r P K f m F) as ff;pose proof (prices _ _ _ _ _ _ _ ff) as pr;destruct ff as [mm fa tt prv paid raw co sc dst L R lam].
 apply and_intro;[eapply and_left;exact fixed|apply and_intro].
 - apply and_intro;[eapply and_left;do 2 eapply and_right;exact cp|apply imp_intro,or_right,under;eapply and_right;exact pr].
 - pose proof (and_right _ _ _ fixed) as all.
   change (derives K (ambient (ren f (worker p s r d)) (ren f (own p)) (guards (ren f p)) (rn f (p 9)) l)) in all;rewrite outer_move in all.
   exact (inherit _ _ old _ _ _ l mm L R lam all).
Qed.
End ArithmeticUniformSweepBeta.
Print Assumptions ArithmeticUniformSweepBeta.advance.
