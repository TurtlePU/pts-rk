(** Source queries required by a retained node. A rigid application
    carries its old operator's query to that operator's actual output.
    A retained lambda pulls a result query back along its own pass. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedCompactRows
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStructural
 ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyUniform ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyPrices ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyStructural ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRetain.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lexical Q).
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation responds:=ArithmeticFusedOccurrenceCopyRequests.responds. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local. Local Abbreviation frame:=ArithmeticUniformSweepStructural.frame.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest.
Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out. Local Abbreviation app:=(binary TApp). Local Abbreviation stamp0:=ArithmeticRankedRedexCases.stamp.
Definition backward G Q p n t l u a:=forall K f i j,ext G K f->derives K(Le i(rank(ren f p)))->derives K(Le j(rank(ren f p)))->
 derives K(key Q true(ren f p)(rn f n)(rn f u)(rn f a)i j)->derives K(key Q true(ren f p)(rn f n)(rn f t)(rn f l)i j).
Definition rekey G Q p n t l u a (H:derives G(responds Q true p n t l u a))(back:backward G Q p n t l u a):
 derives G(responds Q true p n u a u a).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i j m I J ask.
 pose proof (m _ H) as before;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in before.
 exact (ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ _ _ before I J (back _ _ _ _ m I J ask)).
Defined.
Definition routing G Q p (b v:bool) (s:fs) d x y l r h j:Type:=
 if b then if v then backward G Q p(s 1)(source(shape true true)s)(stamp0(shape true true)s)
 (source(dest true true)(out true s d x y l r h j))(stamp0(dest true true)(out true s d x y l r h j)) else unit
 else derives G(Imp(key Q true p(s 1)(s 2)(s 4)(s 7)(s 10))(key Q true p(s 1)x l(s 7)(s 10))).
Theorem root G Q p q d b v s u x y l r h j (S:site G(full Q)p q d(shape b v)s u)
 (F:frame G p b v s d x y l r h j)(route:routing G Q p b v s d x y l r h j):
 derives G(local Q p(s 1)(source(dest b v)(out b s d x y l r h j))(stamp0(dest b v)(out b s d x y l r h j))).
Proof.
 destruct b.
 - apply and_intro.
   + apply imp_intro,false_elim;eapply imp_elim;[apply under|apply here].
     destruct v;apply ArithmeticFusedOccurrenceCopyStructural.different;discriminate.
   + destruct v.
     * eapply rekey;[exact (ArithmeticFusedOccurrenceCopyStructural.retain G (ArithmeticFusedOccurrenceCopyDeep.nested lexical Q) Q p q d true true s u x y l r h j S F)|exact route].
     * apply ArithmeticFusedOccurrenceCopyStructural.no_edge;discriminate.
 - apply and_intro.
   + pose (orig:=ArithmeticFusedOccurrenceCopyMotive.start _ _ _ _ _ _ _ _ _ S).
     pose (query:=ArithmeticFusedOccurrenceCopyPrices.read _ Q _ p q d v s u S (and_left _ _ _ orig)).
     pose (mt:=ArithmeticUniformSweepStructural.advance G p false v s d x y l r h j F).
     pose (lt:=ArithmeticUniformSweepStructural.left _ _ _ _ _ _ _ _ _ _ _ _ F).
     pose (rt:=ArithmeticUniformSweepStructural.right _ _ _ _ _ _ _ _ _ _ _ _ F).
     eapply (ArithmeticFusedOccurrenceCopyPrices.write G Q p d(s 1)x y l r(s 10)(s 7)j(s 6)h Zero);
     [do 2 eapply and_left;exact mt|do 2 eapply and_left;exact lt|do 2 eapply and_left;destruct v;exact rt|exact (imp_elim _ _ _ route query)].
   + apply ArithmeticFusedOccurrenceCopyStructural.no_edge;discriminate.
Qed.
End ArithmeticFusedOccurrenceCopyRetain.
Print Assumptions ArithmeticFusedOccurrenceCopyRetain.root.
