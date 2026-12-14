(** Carry an arbitrary already-generated application through an actual
    substitution. Its input and output rank observers may differ. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticTreeDeductions
 ArithmeticSelectedStampProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceApplicationImages ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopyCaller ArithmeticFusedOccurrenceCopyApplicationView ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyApplicationTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp).
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation sel p n k t l g:=(ArithmeticSelectedStampProgram.selected (p 9)(guard p)n k t l g).
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyApplicationView.reading. Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyApplicationView.language.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Local Ltac lift_fact mv H:=let u:=fresh in pose proof (mv _ H) as u;repeat first[
 rewrite ArithmeticUniformStampObservers.models_ren in u|rewrite ArithmeticOccurrenceCopyDescent.models_ren in u|rewrite ArithmeticOccurrenceCopyDescent.move_ren in u|
 rewrite ArithmeticSelectedStampProgram.selected_rename in u|rewrite ArithmeticUniformStampObservers.guard_ren in u|rewrite ArithmeticBinaryConstructors.binary_rename in u|
 rewrite ArithmeticCallSyntax.pair_rename in u|progress unfold stamp in u|rewrite ArithmeticRankedRedexProgram.fact_rename in u|progress unfold ent in u];exact u.
Definition at_rows G v w p cb n fn x j f a i h d k repl l g flag cap m N u b M old s
 (V:derives G(model v))(W:derives G(models w))(P:derives G(model p))(C:derives G(cm cb))
 (orig:derives G(ent v d n x a i h))(arg:derives G(ent(pars w)cap m repl l g flag))
 (selected:derives G(sel w N k (app fn x)(stamp j f a)g))(act:derives G(move cb k repl l (app fn x)(stamp j f a) u b))
 (et:derives G(Eq u(app(s 2)(s 3))))(el:derives G(Eq b(stamp(s 10)(s 4)(s 5))))(en:derives G(Eq(s 1)M))
 (nodes:ArithmeticRankedRedexCases.data G (op old)p s):derives G(reading p M u b i j).
Proof.
 assert (seen:derives G(move cb k repl l (app fn x)(stamp j f a)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact act]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact act]];repeat first[split|exact tt|apply eq_reflexivity|assumption]. }
 pose (E:=ArithmeticFusedOccurrenceCopyCaller.from_entry G v w p cb n fn x j f a i h d k repl l g flag cap m N old s V W P C orig arg selected seen (snd nodes)).
 eapply (ArithmeticFusedOccurrenceCopyApplicationView.pack G p (s 0) M u b (s 2)(s 3)(s 4)(s 5)i j (s 6)(ArithmeticRankedRedexCases.first_flag (op old)s)(s 8));[exact et| | |].
 - eapply transitivity;[exact el|apply ArithmeticCallCongruence.pair_equal;[get E|apply eq_reflexivity]].
 - eapply ArithmeticFactTransport.transport;[|exact (fst nodes)];repeat first[split|exact tt|apply eq_reflexivity|exact en].
 - eapply ArithmeticFactTransport.transport;[|exact (snd nodes)];repeat first[split|exact tt|apply eq_reflexivity|exact en|get E].
Qed.
Definition at_shape G v w p cb n fn x j f a i h d k repl l g flag cap m N u b M e out hf F y
 (V:derives G(model v))(W:derives G(models w))(P:derives G(model p))(C:derives G(cm cb))
 (orig:derives G(ent v d n x a i h))(arg:derives G(ent(pars w)cap m repl l g flag))
 (selected:derives G(sel w N k (app fn x)(stamp j f a)g))(act:derives G(move cb k repl l (app fn x)(stamp j f a)u b))
 (raw:derives G(Eq u(app F y)))(row:derives G(ent p e M u b out hf)):derives G(reading p M u b i j).
Proof.
 eapply (ArithmeticRankedRedexCases.invert G p e M u b out hf);[exact P|exact row|].
 intros K z mv node s bounds ed en et el eg eh tests data;rewrite ArithmeticFusedOccurrenceCopyApplicationView.reading_ren.
 pose proof (mv _ raw) as rr;cbn [rename_formula] in rr;rewrite ArithmeticBinaryConstructors.binary_rename in rr.
 pose (shape:=transitivity _ _ _ _ et rr).
 destruct node as [leaf|binder|old].
 - destruct leaf;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact shape| |exact shape];discriminate.
 - destruct binder;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact shape| |exact shape];discriminate.
 -
 eapply (at_rows K (ren z v)(ren z w)(ren z p)(ren z cb)(rn z n)(rn z fn)(rn z x)(rn z j)(rn z f)(rn z a)(rn z i)(rn z h)(rn z d)(rn z k)(rn z repl)(rn z l)(rn z g)(rn z flag)(rn z cap)(rn z m)(rn z N)(rn z u)(rn z b)(rn z M) old s);
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G v K z mv V)|lift_fact mv W|exact (ArithmeticRankedOccurrenceInduction.lift_model G p K z mv P)|lift_fact mv C|
 lift_fact mv orig|lift_fact mv arg|lift_fact mv selected|lift_fact mv act|apply symmetry;exact et|apply symmetry;exact el|exact en|exact data].
Qed.
Definition literal G v w p cb n fn x j f a i h d k repl l g flag cap m N u b M e out hf
 (V:derives G(model v))(W:derives G(models w))(P:derives G(model p))(C:derives G(cm cb))
 (orig:derives G(ent v d n x a i h))(arg:derives G(ent(pars w)cap m repl l g flag))
 (selected:derives G(sel w N k (app fn x)(stamp j f a)g))(act:derives G(move cb k repl l (app fn x)(stamp j f a)u b))
 (row:derives G(ent p e M u b out hf)):derives G(reading p M u b i j).
Proof.
 eapply (ArithmeticOccurrenceApplicationImages.raw G cb k repl fn x u _ C (and_left _ _ _ act));intros K z F y mv raw;rewrite ArithmeticFusedOccurrenceCopyApplicationView.reading_ren.
 eapply (at_shape K (ren z v)(ren z w)(ren z p)(ren z cb)(rn z n)(rn z fn)(rn z x)(rn z j)(rn z f)(rn z a)(rn z i)(rn z h)(rn z d)(rn z k)(rn z repl)(rn z l)(rn z g)(rn z flag)(rn z cap)(rn z m)(rn z N)(rn z u)(rn z b)(rn z M)(rn z e)(rn z out)(rn z hf)F y);
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G v K z mv V)|lift_fact mv W|exact (ArithmeticRankedOccurrenceInduction.lift_model G p K z mv P)|lift_fact mv C|
 lift_fact mv orig|lift_fact mv arg|lift_fact mv selected|lift_fact mv act|exact raw|lift_fact mv row].
Qed.
Theorem copy G v w p cb n t parent i j k repl l g flag cap m N u b M e out hf
 (V:derives G(model v))(W:derives G(models w))(P:derives G(model p))(C:derives G(cm cb))
 (O:derives G(reading v n t parent i j))(arg:derives G(ent(pars w)cap m repl l g flag))
 (selected:derives G(sel w N k t parent g))(act:derives G(move cb k repl l t parent u b))(row:derives G(ent p e M u b out hf)):
 derives G(reading p M u b i j).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang G true v t parent n i j);[exact O|].
 intros K z s mv bounds old;rewrite ArithmeticFusedOccurrenceCopyApplicationView.reading_ren.
 pose proof (mv _ act) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
 pose proof (mv _ selected) as sx;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in sx.
 pose (et:=and_left _ _ _ old);pose (el:=and_left _ _ _ (and_right _ _ _ old)).
 eapply (literal K (ren z v)(ren z w)(ren z p)(ren z cb)(rn z n)(s 0)(s 1)(rn z j)(s 2)(s 3)(rn z i)(s 5)(s 4)(rn z k)(rn z repl)(rn z l)(rn z g)(rn z flag)(rn z cap)(rn z m)(rn z N)(rn z u)(rn z b)(rn z M)(rn z e)(rn z out)(rn z hf));
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G v K z mv V)|lift_fact mv W|exact (ArithmeticRankedOccurrenceInduction.lift_model G p K z mv P)|lift_fact mv C|
 get old|lift_fact mv arg| | |lift_fact mv row].
 - eapply ArithmeticFactTransport.transport;[|exact sx];repeat first[split|exact tt|apply eq_reflexivity|exact et|exact el].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp]];repeat first[split|exact tt|apply eq_reflexivity|exact et|exact el].
Qed.
End ArithmeticFusedOccurrenceCopyApplicationTransport.
Print Assumptions ArithmeticFusedOccurrenceCopyApplicationTransport.copy.
