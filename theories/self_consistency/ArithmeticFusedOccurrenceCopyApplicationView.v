(** A bounded occurrence of a surviving application. Its stamp gives
    the caller's codomain grade and the actual ranked operand gives the
    domain grade. Both are tied to the same raw application node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows
 ArithmeticRankedOccurrenceInduction ArithmeticRankedGradeFunctionality ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticUniformSweepSite ArithmeticUniformSweepStructural ArithmeticSelectedLambdaComparison ArithmeticOriginalApplicationOccurrences
 ArithmeticApplicationCopyInterface ArithmeticOccurrenceRouteAlternatives ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyApplicationView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation iface:=ArithmeticApplicationCopyInterface.interface. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Definition fields (p:fs)t l n i j (s:fs):=And (Eq t(app(s 0)(s 1)))(iface p (s 4)n (s 1)l j i(s 2)(s 3)(s 5)).
Lemma fields_ren p t l n i j s f:rename_formula f(fields p t l n i j s)=fields(ren f p)(rn f t)(rn f l)(rn f n)(rn f i)(rn f j)(ren f s).
Proof. unfold fields;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticApplicationCopyInterface.interface_ren;reflexivity. Qed.
Definition language:ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine (ArithmeticOccurrenceRouteAlternatives.Cases (fun _=>6)(fun _=>fields) _ _ _ _).
 - intros b p q t l n i j s v E H;unfold fields,iface,ent;rewrite (E 0),(E 1);do 6 (match goal with |-context[s ?i]=>rewrite (H i) by lia end);reflexivity.
 - intros;apply fields_ren.
 - intros;unfold fields,iface,ent,stamp;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticCallSyntax.pair_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity.
 - intros;unfold fields,iface,ent;repeat first[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_and].
Defined.
Definition reading p n t l i j:=ArithmeticOccurrenceRouteAlternatives.branch language true p t l n i j.
Lemma reading_ren p n t l i j f:rename_formula f(reading p n t l i j)=reading(ren f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_ren. Qed.
Lemma reading_sub p n t l i j f:subst_formula f(reading p n t l i j)=reading(sub f p)(st f n)(st f t)(st f l)(st f i)(st f j).
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_sub. Qed.
Lemma reading_ext p q n t l i j (E:forall k,p k=q k):reading p n t l i j=reading q n t l i j.
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_ext;exact E. Qed.
Lemma reading_bounded p n t l i j:bounded(reading p n t l i j).
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_bounded. Qed.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition pack G p d n t l fn x f a i j pg ph h (T:derives G(Eq t(app fn x)))(L:derives G(Eq l(stamp j f a)))
 (F:derives G(ent p d n fn f pg ph))(X:derives G(ent p d n x a i h)):derives G(reading p n t l i j).
Proof.
 pose (s:=fun k=>nth k [fn;x;f;a;d;h] Zero).
 pose (fx:=fun k=>ArithmeticRankedCompactRows.field G p _ _ _ _ _ _ k F).
 pose (xx:=fun k=>ArithmeticRankedCompactRows.field G p _ _ _ _ _ _ k X).
 assert (B:forall k,k<6->derives G(Le(s k)(p 0))) by (intros k H;do 6 (destruct k as [|k];[first[exact (fx 2)|exact (xx 2)|exact (fx 3)|exact (xx 3)|exact (fx 0)|exact (xx 5)]|]);lia).
 pose (d0:=ArithmeticOccurrenceRouteAlternatives.pack language G true p t l n i j s B (and_intro _ _ _ T (and_intro _ _ _ L X))).
 eapply or_elim;[exact d0|apply here|apply here].
Qed.
Definition original G X n D fn x T o (O:derives G(orig X n D fn x T o)):
 derives G(reading(src X)n(app fn x)(stamp(o 5)(o 10)(o 12))(o 3)(o 5)).
Proof.
 pose (st:=and_right _ _ _ (and_right _ _ _ O)).
 eapply (pack G (src X) Zero n _ _ fn x (o 10)(o 12)(o 3)(o 5)(o 9)(o 11)(o 13));[apply eq_reflexivity|apply eq_reflexivity| |].
 - eapply and_left;eapply and_right;eapply and_left;eapply and_left;do 2 eapply and_right;exact st.
 - eapply and_left;eapply and_right;eapply and_left;do 3 eapply and_right;exact st.
Defined.
Definition match_rows G p q n t l i j s d m fn x f a I J h
 (P:derives G(model p))(Q:derives G(model q))(O:derives G(fields p t l n i j s))
 (raw:derives G(Eq t(app fn x)))(mark:derives G(Eq l(stamp J f a)))(X:derives G(ent q d m x a I h)):
 derives G(And(Eq i I)(Eq j J)).
Proof.
 pose (eq:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ O)) raw).
 pose (st:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ O))) mark).
 pose (arg:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq).
 pose (lab:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ st)).
 apply and_intro;[|eapply ArithmeticPairDeductions.first;exact st].
 eapply (ArithmeticRankedGradeFunctionality.unique G p q (s 4)n d m (s 1)(s 3)i(s 5)I h);[exact P|exact Q|get O|].
 eapply ArithmeticFactTransport.transport;[|exact X];repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;exact arg|apply symmetry;exact lab].
Qed.
Theorem at_site G w p q n i j A d old s u (W:derives G(model w))
 (O:derives G(reading w n (app(s 2)(s 3))(stamp(s 10)(s 4)(s 5)) i j))(S:site G A p q d(op old)s u):
 derives G(And(Eq i(s 7))(Eq j(s 10))).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch language G true w (app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))n i j);[exact O|].
 intros K f r mv bounds data.
 pose (Sf:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ mv S).
 change (derives K(fields (ren f w)(rn f(app(s 2)(s 3)))(rn f(stamp(s 10)(s 4)(s 5)))(rn f n)(rn f i)(rn f j) r)) in data;rewrite ArithmeticBinaryConstructors.binary_rename in data;unfold stamp in data;rewrite !ArithmeticCallSyntax.pair_rename in data.
 eapply (match_rows K (ren f w)(pars(ren f p)) _ _ _ _ _ r _ _ _ _ _ _ _ _ _);[exact (ArithmeticRankedOccurrenceInduction.lift_model G w K f mv W)|
 get (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 Sf))|exact data|apply eq_reflexivity|apply eq_reflexivity|exact (snd(ArithmeticUniformSweepSite.checked Sf))].
Qed.
Theorem retain G w p q n i j A d old s u x y l r h flag (W:derives G(model w))
 (O:derives G(reading w n (app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))i j))(S:site G A p q d(op old)s u)
 (F:ArithmeticUniformSweepStructural.frame G p false old s d x y l r h flag):
 derives G(reading(pars p)(s 1)(app x y)(stamp(s 10)l r)i j).
Proof.
 pose (grades:=at_site _ _ _ _ _ _ _ _ _ _ _ _ W O S).
 pose (right:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepStructural.right _ _ _ _ _ _ _ _ _ _ _ _ F))).
 eapply (pack G (pars p)d(s 1)(app x y)(stamp(s 10)l r)x y l r i j (s 6)h flag);[apply eq_reflexivity| |get (and_left _ _ _ (ArithmeticUniformSweepStructural.left _ _ _ _ _ _ _ _ _ _ _ _ F))|].
 - apply ArithmeticCallCongruence.pair_equal;[apply symmetry;get grades|apply eq_reflexivity].
 - eapply ArithmeticFactTransport.transport;[|exact right];repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;get grades].
Qed.
End ArithmeticFusedOccurrenceCopyApplicationView.
Print Assumptions ArithmeticFusedOccurrenceCopyApplicationView.retain.
