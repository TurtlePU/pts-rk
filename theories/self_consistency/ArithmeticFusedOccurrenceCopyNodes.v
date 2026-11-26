(** Read a retained application or lambda in an actual guarded
    substitution. A source query is transferred on the corresponding
    child or binder, while the numerical pairs are recovered from the
    physical rank entries independently. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticSelectedStampProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepInduction ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyPrices
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyCaller ArithmeticFusedOccurrenceCopyTransport
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation sel p m k t l g:=(ArithmeticSelectedStampProgram.selected(p 9)(guard p)m k t l g). Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem application G Q p w cb n fn x j f a i v d k repl label g h cap m depth old s
 (P:derives G(models p))(W:derives G(models w))(M:derives G(cm cb))
 (source:derives G(good Q p n(app fn x)(stamp j f a)))(rhs:derives G(ent(pars p)d n x a i v))
 (arg:derives G(ent(pars w)cap m repl label g h))(chosen:derives G(sel w depth k(app fn x)(stamp j f a)g))
 (copy:derives G(moves cb k repl label(app fn x)(stamp j f a)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))))
 (after:ArithmeticRankedRedexCases.right G(op old)(pars p)s)
 (carry:derives G(Imp(key Q true p n fn f i j)(key Q true p(s 1)(s 2)(s 4)i j))):
 derives G(key Q true p(s 1)(s 2)(s 4)(s 7)(s 10)).
Proof.
 pose (L:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ source).
 pose (prior:=ArithmeticFusedOccurrenceCopyPrices.read_entry G Q p n fn x f a i j d v ltac:(get P) rhs (and_left _ _ _ L)).
 pose (eqs:=ArithmeticFusedOccurrenceCopyCaller.from_entry G(pars p)w(pars p)cb n fn x j f a i v d k repl label g h cap m depth old s
 ltac:(get P) W ltac:(get P) M rhs arg chosen copy after).
 eapply (ArithmeticFusedOccurrenceCopyRequests.move_key G Q true p(s 1)(s 2)(s 4)i j(s 2)(s 4)(s 7)(s 10));
 [apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply and_left;exact eqs|apply symmetry;eapply and_right;exact eqs|exact (imp_elim _ _ _ carry prior)].
Qed.
Definition backward G Q p N t b m u a:=forall K f i j,ext G K f->derives K(Le i(rank(ren f p)))->derives K(Le j(rank(ren f p)))->
 derives K(key Q true(ren f p)(rn f m)(rn f u)(rn f a)i j)->derives K(key Q true(ren f p)(rn f N)(rn f t)(rn f b)i j).
Theorem lambda G Q p w cb n x l g h N d A t cv dom al bl k depth m u a e out hf
 (P:derives G(models p))(W:derives G(models w))(M:derives G(cm cb))
 (src:derives G(good Q p N(lam A t)(bind cv dom al bl)))(arg:derives G(row w d n x l g h))(sc:derives G(scope w n x))
 (action:derives G(moves cb k x l(lam A t)(bind cv dom al bl)u a))
 (lex:derives G(sel w depth k(lam A t)(bind cv dom al bl)g))(E:derives G(row p e m u a out hf))
 (pull:backward G Q p N(lam A t)(bind cv dom al bl)m u a):derives G(answers Q p m u a u a).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros K f i j mv I J request.
 pose (origin:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ src);pose proof (mv _ origin) as before;rewrite ArithmeticFusedOccurrenceCopyTree.local_ren in before.
 pose (ask:=pull K f i j mv I J request);pose (answer:=ArithmeticFusedOccurrenceCopyRequests.use K Q true(ren f p)(rn f N)(rn f(lam A t))(rn f(bind cv dom al bl))(rn f(lam A t))(rn f(bind cv dom al bl))i j (and_right _ _ _ before)I J ask).
 assert (sh:derives K(ArithmeticFusedOccurrenceCopyHead.shape true(rn f(lam A t)))) by (rewrite ArithmeticBinaryConstructors.binary_rename;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply eq_reflexivity).
 pose proof(mv _ P) as pp;pose proof(mv _ W) as ww;rewrite ArithmeticUniformStampObservers.models_ren in pp,ww.
 pose proof(mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof(mv _ E) as en;pose proof(mv _ arg) as arr;rewrite ArithmeticUniformStampObservers.row_ren in en,arr.
 pose proof(mv _ sc) as sco;unfold scope in sco;rewrite ArithmeticCheckerFacts.fact_rename in sco.
 pose proof(mv _ action) as act;rewrite ArithmeticOccurrenceCopyDescent.move_ren in act.
 pose proof(mv _ lex) as sel0;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in sel0.
 apply imp_intro,under;eapply (ArithmeticFusedOccurrenceCopyTransport.copy K(pars(ren f p))(ren f w)(ren f p)(ren f cb)
 (rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rn f N)(rn f d)(rn f(lam A t))(rn f(bind cv dom al bl))i j(rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)(rn f e)(rn f out)(rn f hf));
 [get pp|exact ww|exact pp|exact mm|exact (imp_elim _ _ _ answer sh)|exact arr|exact sco|exact act|exact sel0|exact en].
Qed.
End ArithmeticFusedOccurrenceCopyNodes.
Print Assumptions ArithmeticFusedOccurrenceCopyNodes.application.
Print Assumptions ArithmeticFusedOccurrenceCopyNodes.lambda.
