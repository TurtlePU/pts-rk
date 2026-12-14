(** Read either kind of original product query at a later call. The
    equalities identifying its two stored tables and their capacity are
    deductions in EA. The witnesses name the exact source judgment. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitConstructors
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedQueryPolicy ArithmeticFusedOccurrenceCopyRequests ArithmeticDevelopedSourceDecode ArithmeticDevelopedSourcePolicy
 ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepSite.
Module ArithmeticDevelopedIssuedSource.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation rho:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation code:=ArithmeticFusedSelectedQuery.code. Local Abbreviation store:=ArithmeticFusedSelectedQuery.store.
Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell. Local Abbreviation permit:=ArithmeticDevelopedSourcePolicy.permission. Local Abbreviation allow:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation index:=ArithmeticFusedSelectedIndexedTable.value. Local Abbreviation prior:=ArithmeticFusedSelectedTypedMarkQuery.value. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition transferred G p B V d n t l i j (E:derives G(Eq(p 29)B))(F:derives G(Eq(p 30)V))(H:derives G(cell p d n t l i j)):
 derives G(cell(store p B V)d n t l i j).
Proof. apply and_intro;[eapply ArithmeticOrderDeductions.right_equality;[apply successor;exact F|exact(and_left _ _ _ H)]|eapply ArithmeticDigitConstructors.table_equality;[exact E|exact(and_right _ _ _ H)]]. Defined.
Definition issued X Z P w k:=Or(index X Z P w k)(prior X Z k).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H)in get a].
Theorem at_seed G X Z P w base Q U D V T oh th p q n t l i j (R:derives G(allow(permit X Z P w base Q U D V T oh th)p q))(K:derives G(key seed true p n t l i j))(f:=rho p):
 derives G(issued(sx f X)(st f Z)(sp f P)(ss f w)(code Zero n t l i j)).
Proof.
 pose(S:=ArithmeticDevelopedSourceDecode.at_site G X Z P w base Q U D V T oh th p q R).
 pose(w':=ss f w);pose(Y:=sx f X);pose(zz:=st f Z);pose(F:=sp f P);pose(W:=cap Y w'). pose(k:=code Zero n t l i j).
 assert(B:derives G(ArithmeticFusedSelectedIndexedTable.book Y zz F w'(st f Q)))by(get S).
 assert(A:derives G(ArithmeticFusedSelectedTypedMarkQuery.book Y zz w'(st f U)))by(get S).
 pose(L:=and_left _ _ _ (and_right _ _ _ S)).
 eapply or_elim;[exact K|apply or_left|apply or_right].
 - pose(site:=store p(st f Q)W). pose(O:=transferred _ p(st f Q)W Zero n t l i j(under _ _ _ (and_left _ _ _ S))(under _ _ _ L)(here _ _)).
   pose(H:=ArithmeticFusedSelectedQuery.read _ site(ArithmeticFusedSelectedIndexedTable.predicate Y zz F w')Zero n t l i j(under _ _ _ B)O).
   rewrite ArithmeticFusedSelectedIndexedTable.pred_inst in H;exact H.
 - pose(a:=ArithmeticFusedSelectedOperandLookup.aux p);pose(site:=store a(st f U)W).
   pose(O:=transferred _ a(st f U)W Zero n t l i j(under _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ S))))(under _ _ _ L)(and_right _ _ _ (here G (And(Eq Zero Zero)(cell a Zero n t l i j))))).
   pose(H:=ArithmeticFusedSelectedQuery.read _ site(ArithmeticFusedSelectedTypedMarkQuery.predicate Y zz)Zero n t l i j(under _ _ _ A)O).
   rewrite ArithmeticFusedSelectedTypedMarkQuery.pred_inst in H;exact H.
Qed.
Definition open_bounded G X Z P w k result (H:derives G(index X Z P w k))
 (go:forall J f s,mv G J f->(forall j,j<18->derives J(Le(s j)(rn f(ArithmeticFusedSelectedQuerySource.width X w))))->derives J(ArithmeticFusedSelectedIndexedQuery.matrix(rx f X)(rn f Z)(rp f P)(rr f w)(rn f k)s)->derives J(rename_formula f result)):derives G result.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun j=>18+j)Var);[apply ArithmeticSourceModelWitnesses.under_block|intros j b;apply under,ArithmeticClauseAssignments.variable_bound;exact b|apply here]. Defined.
Definition open_index G X Z P w k result (H:derives G(index X Z P w k))
 (go:forall J f s,mv G J f->derives J(ArithmeticFusedSelectedIndexedQuery.matrix(rx f X)(rn f Z)(rp f P)(rr f w)(rn f k)s)->derives J(rename_formula f result)):derives G result.
Proof. eapply open_bounded;[exact H|intros J f s m bounds;exact(go J f s m)]. Defined.
End ArithmeticDevelopedIssuedSource.
Print Assumptions ArithmeticDevelopedIssuedSource.at_seed.
