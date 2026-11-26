(** Propagation of either a callee lambda's or a caller application's
    expected pair of classifier grades through physical beta. Store the
    retained body's reading or the replacement's reading at a selected
    variable. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBoundedQuantifierBlocks ArithmeticOccurrenceRouteAlternatives ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps
 ArithmeticSelectedStampProgram ArithmeticTypedEnvironmentSyntax ArithmeticFusedOccurrenceCopyFlow ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyTransport
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyApplicationView ArithmeticFusedOccurrenceCopyApplicationTransport.
Module ArithmeticFusedOccurrenceCopyRoot.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation app_read:=ArithmeticFusedOccurrenceCopyApplicationView.reading. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation sel p m k t l g:=(ArithmeticSelectedStampProgram.selected (p 9)(guard p)m k t l g).
Local Abbreviation scope p n x:=(ArithmeticCheckerFacts.fact (p 3)(Succ(p 1)) Scope [n;x]).
Local Abbreviation firing:=ArithmeticFusedOccurrenceCopyFlow.firing. Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyFlow.observer.
Local Abbreviation before:=ArithmeticFusedOccurrenceCopyFlow.before. Local Abbreviation after:=ArithmeticFusedOccurrenceCopyFlow.after.
Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyFlow.mark. Local Abbreviation price:=ArithmeticFusedOccurrenceCopyFlow.price.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Definition reading (bit:bool):=if bit then ArithmeticFusedOccurrenceCopyInterface.reading else app_read.
Definition requested bit p n t l i j:=Imp(shape bit t)(reading bit p n t l i j).
Definition demand:=requested true.
Lemma requested_bounded bit p n t l i j:bounded(requested bit p n t l i j).
Proof. apply bounded_imp;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq|destruct bit;[apply ArithmeticFusedOccurrenceCopyInterface.reading_bounded|apply ArithmeticFusedOccurrenceCopyApplicationView.reading_bounded]]. Qed.
Definition demand_bounded:=requested_bounded true.
Definition point G bit p n t l u a i j (T:derives G(Eq u t))(L:derives G(Eq a l))(R:derives G(reading bit p n t l i j)):derives G(reading bit p n u a i j).
Proof.
 destruct bit;[exact (ArithmeticFusedOccurrenceCopyInterfaceUse.point G p n t l u a i j T L R)|].
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyApplicationView.language G true p t l n i j);[exact R|].
 intros K f s mv bounds data;change (derives K(rename_formula f(app_read p n u a i j)));rewrite ArithmeticFusedOccurrenceCopyApplicationView.reading_ren.
 pose (old:=and_right _ _ _ data).
 assert (result:derives K(ArithmeticFusedOccurrenceCopyApplicationView.fields (rs f p)(rename_term f u)(rename_term f a)(rename_term f n)(rename_term f i)(rename_term f j)s)).
 { apply and_intro;[eapply transitivity;[exact (mv _ T)|eapply and_left;exact data]|apply and_intro;[eapply transitivity;[exact (mv _ L)|eapply and_left;exact old]|eapply and_right;exact old]]. }
 pose (D:=ArithmeticOccurrenceRouteAlternatives.pack ArithmeticFusedOccurrenceCopyApplicationView.language K true (rs f p) _ _ _ _ _ s bounds result).
 eapply or_elim;[exact D|apply here|apply here].
Qed.
Definition carry G bit w p q cb n x l g h N d t b i j k depth m u a e out hf
 (W:derives G(model w))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm cb))
 (O:derives G(reading bit w N t b i j))(arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))(act:derives G(move cb k x l t b u a))
 (sel0:derives G(sel p depth k t b g))(E:derives G(row q e m u a out hf)):derives G(reading bit (pars q)m u a i j).
Proof.
 destruct bit.
 - exact (ArithmeticFusedOccurrenceCopyTransport.copy G w p q cb n x l g h N d t b i j k depth m u a e out hf W P Q M O arg sc act sel0 E).
 - eapply (ArithmeticFusedOccurrenceCopyApplicationTransport.copy G w p(pars q)cb N t b i j k x l g h d n depth u a m e out hf);
   [exact W|exact P|eapply and_left;eapply and_right;exact Q|exact M|exact O|eapply and_left;exact arg|exact sel0|exact act|eapply and_left;exact E].
Qed.
Local Ltac twice H:=do 2 apply under;exact H.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem propagate_kind G bit w p q cb n x l g h N d t b i j k depth m u a e out hf
 (W:derives G(model w))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm cb))
 (body:derives G(requested bit w N t b i j))(argument:derives G(Imp (picked cb k t)(requested bit (pars q)m x l i j)))
 (arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))(act:derives G(move cb k x l t b u a))
 (sel0:derives G(sel p depth k t b g))(E:derives G(row q e m u a out hf)):
 derives G(requested bit (pars q)m u a i j).
Proof.
 apply imp_intro;pose (J:=shape bit u::G).
 pose (alternatives:=ArithmeticFusedOccurrenceCopyChoice.both_shapes J bit cb k x l t b u a (under _ _ _ M)(under _ _ _ act)(here _ _)).
 eapply or_elim;[exact alternatives| |].
 - eapply (carry _ bit w p q cb n x l g h N d t b i j k depth m u a e out hf);
   [twice W|twice P|twice Q|twice M|eapply imp_elim;[twice body|apply here]|twice arg|twice sc|twice act|twice sel0|twice E].
 - match goal with |-derives (?Z::_) _=>pose (picked0:=here J Z) end.
   eapply (point _ bit (pars q)m x l u a i j);[get picked0|get picked0|].
   eapply imp_elim;[eapply imp_elim;[twice argument|get picked0]|get picked0].
Qed.
Theorem firing_root G bit fp w (F:firing G fp) N i j (W:derives G(model w))
 (body:derives G(requested bit w N (after F 3)(after F 11)i j))
 (argument:derives G(Imp (picked(box fp) Zero (after F 3))(requested bit (pars(obs F))(before F 1)(after F 6)(after F 7)i j)))
 (E:derives G(ArithmeticUniformSweepBeta.post(obs F)(before F)(after F)(price F)(mark F)(ArithmeticFusedOccurrenceCopyFlow.flag G fp F))):
 derives G(requested bit (pars(obs F))(before F 1)(after F 9)(mark F)i j).
Proof.
 pose (p:=obs F);pose (s:=before F);pose (r:=after F);pose (d:=price F);pose (fr:=ArithmeticFusedOccurrenceCopyFlow.frame F).
 pose (M:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 eapply (propagate_kind G bit w p p (box fp)(s 1)(r 6)(r 7)(s 7)(r 8)N d(r 3)(r 11)i j Zero (Succ(s 1))(s 1)(r 9)(mark F)d(s 10)(ArithmeticFusedOccurrenceCopyFlow.flag G fp F));
 [exact W|exact M|exact M|exact (ArithmeticFusedOccurrenceCopyFlow.models G fp F)|exact body|exact argument|
 eapply and_left;exact (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr)|exact (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr)|
 exact (ArithmeticFusedOccurrenceCopyFlow.copied G fp F)| |get E].
 pose (V:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact V].
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;eapply and_left;exact (ArithmeticFusedOccurrenceCopyFlow.comparison F)].
Qed.
Definition propagate G:=propagate_kind G true.
Definition at_firing G:=firing_root G true.
End ArithmeticFusedOccurrenceCopyRoot.
Print Assumptions ArithmeticFusedOccurrenceCopyRoot.at_firing.
