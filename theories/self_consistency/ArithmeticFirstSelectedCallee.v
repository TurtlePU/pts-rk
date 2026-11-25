(** A variable callee in the original application: identify the actual
    argument selected by its first substitution, at the returned lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses ArithmeticTypedVariableRoute ArithmeticVariableRouteSyntax ArithmeticVariableRouteBounds ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceVariableAction ArithmeticRouteFirstSelection ArithmeticApplicationOccurrenceRoutes ArithmeticApplicationOccurrenceReturn ArithmeticFirstApplicationRoutes ArithmeticSharedApplicationReturn ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticSingletonActionWord ArithmeticFirstApplicationReturn ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCallSyntax.
Module ArithmeticFirstSelectedCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation frame:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Abbreviation code:=ArithmeticOccurrenceRoutes.code.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation path:=ArithmeticTypedVariableRoute.state.
Local Abbreviation observed:=ArithmeticFirstApplicationRoutes.received.
Local Abbreviation original:=ArithmeticFirstApplicationRoutes.original.
Local Abbreviation observer:=ArithmeticSharedApplicationReturn.observers.
Local Abbreviation word:=ArithmeticFirstApplicationRoutes.word.
Local Abbreviation returned:=ArithmeticApplicationOccurrenceReturn.returned.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let B:=constr:(and_right _ _ _ A) in get B].
Definition result G (q:fs) z d c n k x e m u a Z:=forall K f len,ext G K f->
 derives K (num (box(rs f q))(rn f c)(rn f k))->
 derives K (Le len(rn f d))->
 derives K (live (rs f q)(rn f z) len Zero(rn f n)(rn f x)(rn f e)(rn f m)(rn f u)(rn f a))->derives K (rename_formula f Z).
Theorem from_path G X p q o z H n D c l g h d w k x e m u a B t Z
 (S:derives G (shared p q o z (carrier(obs X)) H))(T:derives G (tables(frame p)))(C:derives G (payload X (Succ n) D (var c)g l h))
 (F:derives G (Le d H))(R:derives G (live q z d w (Succ n)(var c) l m u a))(E:derives G (Eq u (lam B t)))
 (B0:derives G (Le(Succ w)(Exp(width z))))(W:derives G (Eq w(code k x e)))(go:result G q z d c n k x e m u a Z):derives G Z.
Proof.
 pose proof (ArithmeticTypedVariableRoute.initialize _ _ _ _ _ _ _ _ _ _ _ _ _ S T C) as init.
 pose proof (ArithmeticTypedVariableRoute.at_lambda _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S T C F R E) as branch.
 eapply (ArithmeticVariableRouteSyntax.open_branch G true (path p q z H (Succ n)c l) d w m u a);[exact branch|].
 intros K f r mv bound O;pose proof (mv _ init) as M;rewrite ArithmeticVariableRouteBounds.seed_ren in M.
 pose proof (mv _ B0) as BD;cbn [rename_formula rename_term] in BD;rewrite ArithmeticOccurrenceRouteLive.width_ren in BD.
 pose proof (mv _ W) as Eqw;unfold code in Eqw;cbn [rename_formula rename_term] in Eqw;rewrite ArithmeticCallSyntax.invoke_rename in Eqw.
 pose proof (ArithmeticTypedVariableRoute.from_event K _ _ _ _ _ _ r (rn f n)(rn f k)(rn f x)(rn f e) M O BD Eqw (eq_reflexivity _ _)) as event.
 pose proof (and_left _ _ _ event) as agree;pose proof (and_left _ _ _ O) as pre.
 eapply (go K f (r 7) mv);[|get O|eapply and_right;exact event].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact pre];repeat first [split|exact tt|apply eq_reflexivity|get agree].
Qed.
Theorem from_packet G X p q obs0 z H (s r:fs) c arg l h V C a v y b u j d m B t L Z
 (I:derives G (observed X obs0 s (var c) arg r l h V C a v (observer p) q z H (frame p 0)(frame p 1) y b u j))
 (T:derives G (tables(frame p)))(F:derives G (Le d H))
 (R:derives G (live q z d (word z s l)(Succ(s 0))(var c)(r 10)m (lam B t)L))
 (go:result G q z d c (s 0) Zero (s 5) l m (lam B t) L Z):derives G Z.
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ I)) as src;pose proof (and_left _ _ _ src) as orig.
 pose proof (and_right _ _ _ (and_right _ _ _ orig)) as marks.
 assert (M:derives G (shared p q (original s V C) z (carrier(obs X)) H)) by get I.
 assert (W:derives G (Eq(word z s l)(code Zero (s 5) l))) by (apply ArithmeticSingletonActionWord.at_zero;apply eq_reflexivity).
 pose proof (ArithmeticApplicationOccurrenceRoutes.fields G X z (s 0)(s 1)(s 5)(s 4) l h ltac:(get M) ltac:(get src)) as limits.
 eapply (from_path G X p q (original s V C) z H (s 0)(extend(s 1)(s 2)) c (r 10)(r 9)(r 11) d (word z s l) Zero (s 5) l m (lam B t) L B t Z);[exact M|exact T|get marks|exact F|exact R|apply eq_reflexivity| |exact W|exact go].
 eapply left_equality;[apply successor,symmetry;exact W|apply ArithmeticOccurrenceRouteBudget.digit;[apply zero|get limits|get limits]].
Qed.
Theorem at_return G X p q obs0 z H (s r:fs) c arg l h V C a v y b u j i (ss rr:fs) L Z
 (I:derives G (observed X obs0 s (var c) arg r l h V C a v (observer p) q z H (frame p 0)(frame p 1) y b u j))
 (T:derives G (tables(frame p)))(F:derives G (Le(Succ i) H))
 (O:derives G (returned X q z i (word z s l)(Succ(s 0))(extend(s 1)(s 2))(var c) arg (s 7) r ss rr L))
 (go:result G q z (Succ i)c (s 0) Zero(s 5) l (ss 1)(lam(rr 2)(rr 3))(rr 4) Z):derives G Z.
Proof. eapply (from_packet G X p q obs0 z H s r c arg l h V C a v y b u j (Succ i)(ss 1)(rr 2)(rr 3)(rr 4));[exact I|exact T|exact F|get (and_left _ _ _ O)|exact go]. Qed.
End ArithmeticFirstSelectedCallee.
Print Assumptions ArithmeticFirstSelectedCallee.at_return.
