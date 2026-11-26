(** A full decorated pass preserves a variable head through every
    application in its spine. A beta on that spine is impossible:
    the observed returned function would be both inert and a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions
 ArithmeticRankedOccurrenceInduction ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases
 ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticOccurrenceVariableAction ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticFusedOccurrenceCopySpineInduction ArithmeticFusedOccurrenceCopySpineFlow ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopySpineInduction.rr. Local Abbreviation rel:=ArithmeticFusedOccurrenceCopySpineInduction.rel.
Local Abbreviation smaller:=ArithmeticFusedOccurrenceCopySpineFlow.smaller. Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Definition env D Z(P:fs)i:=match i with 0=>D|1=>Z|S(S j)=>P j end.
Definition tail (s:fs)i:=s(2+i).
Definition action(p:fs)c t l u a (_:term):=seen(tail p)c t l u a.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p c t l u a _=>ltac:(apply ArithmeticCheckerFacts.fact_bounded))
 (fun p q c t l u a h e=>ltac:(unfold action,seen,tail;repeat rewrite e;reflexivity))
 (fun p c t l u a h f=>ltac:(unfold action,seen;rewrite ArithmeticLiftedPassProgram.fact_ren;reflexivity))
 (fun p c t l u a h f=>ltac:(unfold action,seen;rewrite ArithmeticLiftedPassProgram.fact_sub;reflexivity)).
Definition room G P D c t l u a (H:derives G(Le(P 0)D))(E:derives G(seen P c t l u a)):rooms G D c l u a.
Proof.
 pose(fld:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _(ArithmeticCheckerFacts.field_bound G _ _ Shift[c;t;l;u;a]i E)).
 intros [|[|[|[|j]]]] b;[exact(transitive _ _ _ _ (fld 4) H)|exact(transitive _ _ _ _ (fld 3) H)|exact(transitive _ _ _ _(fld 2) H)|exact(transitive _ _ _ _(fld 0) H)|lia].
Defined.
Definition table_ren G p K f(mv:ext G K f)(M:derives G(tables(tail p))):derives K(tables(tail(ren f p))).
Proof. pose proof(mv _ M)as e;unfold tables in e;rewrite ArithmeticLiftedPassProgram.model_ren in e;exact e. Defined.
Definition variable G p c x l u a(B:rooms G(p 0)c l u a)(T:derives G(model(p 0)(p 1)))(M:derives G(tables(tail p)))(E:derives G(rel motive p c(var x)l u a)):derives G(row(p 0)(p 1)u).
Proof.
 pose(eq:=and_left _ _ _ (ArithmeticOccurrenceVariableAction.sweep G(tail p)c x l u a M E)).
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[apply symmetry;exact eq|eapply ArithmeticFusedOccurrenceCopyVariableSpine.variable_at;[exact T|eapply left_equality;[exact eq|exact(B 1 ltac:(lia))]]].
Defined.
Theorem application G p c f x l u a(B:rooms G(p 0)c l u a)(T:derives G(model(p 0)(p 1)))(M:derives G(tables(tail p)))(W:derives G(Le(tail p 0)(p 0)))
 (IH:smaller G motive p f)(E:derives G(rel motive p c(app f x)l u a)):derives G(row(p 0)(p 1)u).
Proof.
 eapply(ArithmeticLiftedPassCases.invert G(tail p)c(app f x)l u a _ M E);intros J g mv code s en et el eu ez data.
 rewrite ArithmeticBinaryConstructors.binary_rename in et;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.row_ren.
 pose proof(mv _ T)as table;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in table.
 destruct code as [bit|bit|hd|];[destruct bit|destruct bit| |].
 1-4:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate.
 all:pose(ef:=ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ et);
 pose(incoming:=and_left _ _ _ data);
 lazymatch type of incoming with derives _ (ArithmeticLiftedPassConstructors.first _ ?k _) =>
 set(fn:=ArithmeticLiftedPassProgram.function k s);set(mark:=ArithmeticLiftedPassProgram.function_label k s) end.
 all:assert(child:derives J(seen(tail(ren g p))(s 0)(rn g f)(s 3)fn mark))by
   (eapply ArithmeticFactTransport.transport;[|exact incoming];repeat first[split|exact tt|apply eq_reflexivity|exact ef]).
 all:pose(answer:=IH J g(s 0)(s 3)fn mark mv(room J(tail(ren g p))(rn g(p 0))_ _ _ _ _ (mv _ W) child)child).
 - eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[exact eu|].
   eapply ArithmeticFusedOccurrenceCopyVariableSpine.application_at;[exact table|eapply left_equality;[apply symmetry;exact eu|exact(mv _(B 1 ltac:(lia)))]|exact answer].
 - apply false_elim;exact(ArithmeticFusedOccurrenceCopySpineClosed.no_lambda_row J(rn g(p 0))(rn g(p 1))(s 7)(s 11)table answer).
Qed.
Theorem at_table G D Z P c t l u a(T:derives G(model D Z))(M:derives G(tables P))(W:derives G(Le(P 0)D))(E:derives G(seen P c t l u a))(H:derives G(row D Z t)):derives G(row D Z u).
Proof.
 pose(e:=env D Z P);eapply(ArithmeticFusedOccurrenceCopySpineFlow.through G motive e c t l u a T);[|exact(room _ _ _ _ _ _ _ _ W E)|exact H|exact E].
 constructor;[intros J g p mv ep c0 x l0 z a0 B R|intros J g p mv ep c0 f x l0 z a0 B ih R].
 all:assert(m:derives J(tables(tail p)))by(pose proof(mv _ M)as h;unfold tables in h|-*;rewrite ArithmeticLiftedPassProgram.model_ren in h;unfold tail;repeat rewrite ep;exact h);
 assert(n:derives J(model(p 0)(p 1)))by(rewrite(ep 0),(ep 1);pose proof(mv _ T)as h;rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren in h;exact h).
 - exact(variable J p c0 x l0 z a0 B n m R).
 - eapply(application J p c0 f x l0 z a0 B n m);[unfold tail;repeat rewrite ep;exact(mv _ W)|exact ih|exact R].
Qed.
Theorem move G D P c t l u a(M:derives G(tables P))(W:derives G(Le(P 0)D))(E:derives G(seen P c t l u a))(H:derives G(inert D t)):derives G(inert D u).
Proof. apply ArithmeticFusedOccurrenceCopySpineClosed.intro;intros J f Z mv small T.
 pose proof(mv _ M)as m;unfold tables in m;rewrite ArithmeticLiftedPassProgram.model_ren in m.
 pose proof(mv _ E)as e;unfold seen in e;rewrite ArithmeticLiftedPassProgram.fact_ren in e;pose proof(mv _ H)as h;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in h.
 exact(at_table J(rn f D)Z(ren f P)(rn f c)(rn f t)(rn f l)(rn f u)(rn f a)T m(mv _ W)e(ArithmeticFusedOccurrenceCopySpineClosed.at_table J _ _ Z small T h)).
Qed.
End ArithmeticFusedOccurrenceCopySpineSweep.
Print Assumptions ArithmeticFusedOccurrenceCopySpineSweep.move.
