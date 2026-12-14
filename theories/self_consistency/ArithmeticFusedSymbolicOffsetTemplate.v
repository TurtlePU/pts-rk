(** Leave the offset family and original capture fixed while instantiating
    the five site coordinates in either coded path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticSubstitutionComposition
 ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicOffsetTemplate.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Definition template m Q F (r:nat->term) n k C D u:=site (up_parameters m Q)(O.up_parameters m F)(fun i=>up m(r i))(Var n)(Var k)(Var C)(Var D)(Var u).
Lemma origin_eq Q F (r t:nat->term)n k C D u (eqs:forall i,i<4->r i=t i):site Q F r n k C D u=site Q F t n k C D u.
Proof. unfold site;rewrite (eqs 0) by lia;f_equal;f_equal;f_equal;unfold ArithmeticFusedSymbolicOffsetEvidence.evidence;apply f_equal,ArithmeticFusedSymbolicOffsetEvidence.point_ext;intros j hj;rewrite eqs by exact hj;reflexivity. Qed.
Lemma tail m f s t:subst_term(assign m (ren f Var)s)(up m t)=rn f t.
Proof. unfold up;rewrite subst_rename_term,<-ArithmeticSubstitutionComposition.term_variables;apply subst_term_ext;intro i;unfold assign,ren.
 assert (eq:(m+i <? m)=false) by (apply Nat.ltb_ge;lia). rewrite eq;replace (m+i-m) with i by lia;reflexivity. Qed.
Lemma original m Q f s:subst_parameters (assign m(ren f Var)s)(up_parameters m Q)=rename_parameters f Q.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply tail. Qed.
Lemma offset m F f s:O.subst_parameters (assign m(ren f Var)s)(O.up_parameters m F)=O.rename_parameters f F.
Proof. unfold O.up_parameters,O.rename_parameters,O.subst_parameters;rewrite O.map_parameters_compose;apply O.map_parameters_ext;intro t;apply tail. Qed.
Definition eval m n k C D u Q F r f s (a:n<m)(b:k<m)(c:C<m)(d:D<m)(e:u<m):
 val m (template m Q F r n k C D u)(ren f Var)s=site (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(s n)(s k)(s C)(s D)(s u).
Proof. unfold val,template;rewrite ArithmeticFusedSymbolicOffsetSite.site_sub,original,offset;cbn [subst_term];
 assert (at0:forall i,i<m->assign m(ren f Var)s i=s i) by (intros i lt0;unfold assign;rewrite (proj2(Nat.ltb_lt _ _)lt0);reflexivity).
 rewrite (at0 _ a),(at0 _ b),(at0 _ c),(at0 _ d),(at0 _ e);
 apply origin_eq;intros j _;apply tail. Qed.
Lemma eval0 m n k C D u Q F r s (a:n<m)(b:k<m)(c:C<m)(d:D<m)(e:u<m):
 val m (template m Q F r n k C D u) Var s=site Q F r (s n)(s k)(s C)(s D)(s u).
Proof.
 pose proof (eval m n k C D u Q F r (fun i=>i)s a b c d e) as h.
 assert (eqQ:rename_parameters(fun i=>i)Q=Q) by (unfold rename_parameters;rewrite <-(map_parameters_identity Q) at 2;apply map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 assert (eqF:O.rename_parameters(fun i=>i)F=F) by (unfold O.rename_parameters;rewrite <-(O.map_parameters_identity F) at 2;apply O.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite eqQ,eqF in h;etransitivity;[exact h|];apply origin_eq;intros;apply ArithmeticClauseRenaming.term_identity.
Qed.
Definition transport G Q F r n k C D u n' k' C' D' u'
 (en:derives G (Eq n n'))(ek:derives G (Eq k k'))(ec:derives G (Eq C C'))(ed:derives G (Eq D D'))(eu:derives G (Eq u u'))(h:derives G (site Q F r n k C D u)):derives G (site Q F r n' k' C' D' u').
Proof.
 pose (a:=fun i=>nth i [n;k;C;D;u]Zero);pose(b:=fun i=>nth i[n';k';C';D';u']Zero).
 change (derives G (site Q F r (b 0)(b 1)(b 2)(b 3)(b 4))).
 rewrite <-(eval0 5 0 1 2 3 4 Q F r b ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 eapply (ArithmeticFusedSymbolicVectorEquality.transport G 5 _ Var a b);[intros [|[|[|[|[|i]]]]] hi;try lia;assumption|].
 rewrite eval0 by lia;exact h.
Qed.
End ArithmeticFusedSymbolicOffsetTemplate.
Print Assumptions ArithmeticFusedSymbolicOffsetTemplate.transport.
