(** Allocate one pair of splice tables and construct the cutoff-zero frame
    from the receiving WF. The raw, six and label banks are otherwise fixed. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticPairSquaring.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptOperandWeakening Require Conversion Result Install.
From ManuscriptOperandInsertion Require TelescopePrice InsertionBank.
From ManuscriptOperandWalk Require Import WalkCalls.
From ManuscriptOperandWalk Require Six InitialContext.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Definition params (a:env) LV LH X O z b I B (i:nat):=match i with
 |12=>LV|13=>LH|14=>X|15=>O|16=>z|17=>b|18=>Workspace.price b|19=>I|20=>B|_=>WalkState.bank a i end.
Theorem weaken G a LV LH X O z b n D E C j c s h A g u v U
 (fund:derives G(funded a))(oldlabels:derives G(CertificateLabels.model LV LH))
 (newlabels:derives G(CertificateLabels.model X O))(lr:derives G(Le(Workspace.price(a 6))X))(rr:derives G(Le(Workspace.price(a 6))(a 8)))
 (sz:derives G(Le(a 0)z))(cx:derives G(Le(TelescopePrice.ceiling z)b))(sq:derives G(Le(ArithmeticPairSquaring.square z)b))
 (room:derives G(Le(Workspace.price b)(a 6)))(fits:Install.fit G z[C;j;ext D C;ext E j])
 (well:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)(ext D C)(ext E j)))
 (src:derives G(CertificateLabels.paired LV LH(a 0)(a 1)n D E c s h A g))
 (s1:derives G(graph(a 2)(a 3)Zero s u))(s2:derives G(graph(a 2)(a 3)Zero h v))(s3:derives G(graph(a 2)(a 3)Zero A U)):
 derives G(Result.proof_at X O(a 10)(a 11)(Succ n)(ext D C)(ext E j)c u v U g).
Proof.
 pose(zb:=transitive _ _ _ _ (ArithmeticPairSquaring.lower G z)sq);pose(six:=and_left _ _ _ src).
 assert(roots:Install.fit G b[n;D;C]).
 { collect;first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 six)(transitive _ _ _ _ sz zb))|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 six)(transitive _ _ _ _ sz zb))|
 exact(transitive _ _ _ _ (fits C ltac:(cbn;auto))zb)]. }
 eapply(InsertionBank.allocate G a n D C(ext E j)b _ roots well).
 intros J f m B I bB bI tab ins;rewrite Result.proof_ren;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose(a':=mapped(rn f)a);pose(p:=params a'(rn f LV)(rn f LH)(rn f X)(rn f O)(rn f z)(rn f b)I B).
 pose proof(m _ fund)as ff;rewrite funded_ren in ff.
 assert(S:support J p).
 { constructor.
   - exact ff.
   - pose proof(m _ oldlabels)as t;rewrite Conversion.labels_ren in t;exact t.
   - pose proof(m _ newlabels)as t;rewrite Conversion.labels_ren in t;exact t.
   - pose proof(m _ lr)as t;cbn[rename_formula]in t;unfold Workspace.price in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
   - pose proof(m _ rr)as t;cbn[rename_formula]in t;unfold Workspace.price in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
   - exact tab.
   - exact(m _ sz).
   - pose proof(m _ cx)as t;cbn[rename_formula]in t;rewrite ceiling_ren in t;exact t.
   - exact(m _ sq).
   - pose proof(m _ room)as t;cbn[rename_formula]in t;unfold Workspace.price in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
   - apply reflexive. }
 pose proof(m _ src)as pair;rewrite Result.pair_ren in pair.
 pose proof(m _ well)as w;rewrite VariablePremises.wf_ren in w;unfold ext in w;rewrite !ArithmeticBinaryConstructors.binary_rename in w.
 pose proof(Conversion.mapped_fit _ _ _ _ _ m fits)as fi;cbn[map]in fi;unfold ext in fi;rewrite !ArithmeticBinaryConstructors.binary_rename in fi.
 pose(state:=InitialContext.root J p(rn f n)(rn f D)(rn f E)(rn f C)(rn f j)(rn f c)(rn f s)(rn f A)(rn f g)
 S(and_left _ _ _ pair)fi w ins).
 pose proof(m _ s1)as d1;pose proof(m _ s2)as d2;pose proof(m _ s3)as d3;rewrite graph_ren in d1,d2,d3.
 exact(Six.insert J p _ _ _ _ _ _ _ _ _ _ _ _ _ _ S state pair
 (old_shift _ a' _ _ ff d1)(old_shift _ a' _ _ ff d2)(old_shift _ a' _ _ ff d3)).
Qed.
Print Assumptions weaken.
