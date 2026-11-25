(** A normal, zero-cap stamped input takes an actual diagonal edge in the
    ordinary lifted pass. The raw term and the whole stamp are preserved. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticStationaryPassNodes ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticWorkerBodyParallelProgram ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticZeroCapStationary.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation query:=ArithmeticLiftedPassProgram.query.
Local Abbreviation cap:=ArithmeticStationaryPassNodes.cap.
Local Abbreviation app:=(binary TApp).
Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Abbreviation mark:=app_stamp.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let B:=constr:(and_right _ _ _ A) in get B].
Definition inspect G (p:fs) d n t l g Z (M:derives G (model_at p))(O:derives G (entry p d n t l g Zero))
 (go:forall K f v x z,ext G K f->derives K (Eq(rn f t)(rigid v x z))->derives K (Le x(rn f(p 0)))->derives K (Le z(rn f(p 0)))->derives K (rename_formula f Z)):derives G Z.
Proof.
 eapply (invert G p d n t l g Zero);[exact M|exact O|];intros K f mv k s B ed en et el eg eh T D.
 destruct k as [[]|[]|[]].
 - eapply (go K f ArithmeticWorkerBodyParallelProgram.VariableHead (s 2) Zero mv);[apply symmetry;exact et|apply B;cbn;lia|apply zero].
 - eapply (go K f ArithmeticWorkerBodyParallelProgram.SortHead (s 2) Zero mv);[apply symmetry;exact et|apply B;cbn;lia|apply zero].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|exact eh].
 - eapply (go K f ArithmeticWorkerBodyParallelProgram.ProductHead (s 2)(s 3) mv);[apply symmetry;exact et|apply B;cbn;lia|apply B;cbn;lia].
 - eapply (go K f ArithmeticWorkerBodyParallelProgram.ApplicationHead (s 2)(s 3) mv);[apply symmetry;exact et|apply B;cbn;lia|apply B;cbn;lia].
 - eapply (go K f ArithmeticWorkerBodyParallelProgram.ApplicationHead (s 2)(s 3) mv);[apply symmetry;exact et|apply B;cbn;lia|apply B;cbn;lia].
Qed.
Definition change G q n f x a u v b F T (E:derives G (Eq f F))(N:derives G (Eq u T))(R:derives G (seen q n (app f x) a (app u v)b)):derives G (seen q n (app F x)a (app T v)b).
Proof. eapply ArithmeticFactTransport.transport;[|exact R];repeat first [split|exact tt|apply eq_reflexivity|apply binary_equal;[exact E|apply eq_reflexivity]|apply binary_equal;[exact N|apply eq_reflexivity]]. Defined.
Definition app_kept G p q d n t l g u r j (M:derives G (model_at p))(E:derives G (entry p d n t l g Zero))(P:derives G (tables q))(S:derives G (Le (cap(p 0))(q 0)))
 (N:derives G (Le n(q 0)))(T:derives G (Le t(q 0)))(U:derives G (Le u(q 0)))(L:derives G (Le l(q 0)))(R:derives G (Le r(q 0)))(J:derives G (Le j(q 0)))
 (H:derives G (Le (query n (app t u)(mark j l r)(app t u)(mark j l r))(q 0)))
 (A:derives G (seen q n t l t l))(B:derives G (seen q n u r u r)):derives G (seen q n (app t u)(mark j l r)(app t u)(mark j l r)).
Proof.
 eapply (inspect _ _ _ _ _ _ _ _ M E);intros K f v x z mv F X Z.
 pose proof (mv _ P) as pp;unfold tables in pp;rewrite ArithmeticLiftedPassProgram.model_ren in pp.
 pose proof (mv _ (ArithmeticStationaryPassNodes.room _ _ _ S)) as room.
 pose proof (mv _ A) as aa;pose proof (mv _ B) as bb;rewrite ArithmeticLiftedPassFunctionality.seen_ren in aa,bb|-*;rewrite binary_rename;unfold mark;rewrite !ArithmeticCallSyntax.pair_rename.
 pose proof (mv _ H) as hh;unfold query in hh;cbn [rename_formula] in hh;rewrite ArithmeticCallSyntax.invoke_rename in hh;cbn [map] in hh;rewrite !binary_rename in hh;unfold mark in hh;rewrite !ArithmeticCallSyntax.pair_rename in hh.
 eapply change;[apply symmetry;exact F|apply symmetry;exact F|].
 eapply (ArithmeticStationaryPassNodes.keep K (ren f q) v (rn f n)x z(rn f u)(rn f l)(rn f r)(rn f j));[exact pp|exact (mv _ N)|eapply left_equality;[exact F|exact (mv _ T)]|exact (mv _ U)|exact (mv _ L)|exact (mv _ R)|exact (mv _ J)|eapply transitive;[exact X|exact room]|eapply transitive;[exact Z|exact room]| | |exact bb].
 - eapply left_equality;[|exact hh];apply ArithmeticFactTransport.call_equal;repeat first [split|apply eq_reflexivity|exact tt|apply binary_equal;[exact F|apply eq_reflexivity]].
 - eapply ArithmeticFactTransport.transport;[|exact aa];repeat first [split|apply eq_reflexivity|exact F|exact tt].
Qed.
Definition pass (p:fs)(i:nat):=p(4+i).
Definition action (p:fs) d n t l (g h:term):=Imp(Eq d Zero)(seen(pass p)n t l t l).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(unfold action;apply bounded_imp;[constructor|apply ArithmeticCheckerFacts.fact_bounded]))
 (fun p q d n t l g h E=>ltac:(unfold action,seen,pass;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,seen,ArithmeticLiftedPassProgram.fact;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,seen,ArithmeticLiftedPassProgram.fact;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst;reflexivity)).
Definition build G p k s (M:derives G (model_at p))(P:derives G (tables(pass p)))(S:derives G (Le(cap(p 0))(pass p 0)))
 (F:forall i,i<arity k->derives G (Le(s i)(p 0)))(D0:derives G (Eq(s 0) Zero))
 (T:derives G (constraints k s))(D:data G k p s)(I:ArithmeticRankedOccurrenceInduction.mapped G motive k p s)
 (O:derives G (entry p (s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))):
 derives G (seen(pass p)(s 1)(source k s)(stamp k s)(source k s)(stamp k s)).
Proof.
 pose proof (ArithmeticStationaryPassNodes.headroom _ _ _ _ _ S O) as hd.
 assert (room:forall i,i<arity k->derives G (Le(s i)(pass p 0))) by (intros i e;eapply transitive;[apply F;exact e|apply ArithmeticStationaryPassNodes.room;exact S]).
 destruct k as [v|v|v].
 - destruct v;eapply ArithmeticStationaryPassNodes.leaf;first [exact P|exact hd|apply zero|apply room;cbn;lia].
 - destruct I as [a b];destruct v;[eapply (ArithmeticStationaryPassNodes.binder G (pass p) true (s 1)(s 2)(s 3)(s 4)(s 5)(s 11)(s 10))|eapply (ArithmeticStationaryPassNodes.binder G (pass p) false (s 1)(s 2)(s 3)(s 4)(s 5) Zero (s 10))];first [exact P|exact hd|apply zero|apply room;cbn;lia|eapply imp_elim;[exact a|exact D0]|eapply imp_elim;[exact b|exact D0]].
 - destruct I as [a b];destruct D as [A B];destruct v.
   + apply false_elim;eapply imp_elim;[apply (ArithmeticDiscreteOrder.successor_impossible G (s 7))|eapply (transitive G _ Zero);[eapply right_equality;[exact D0|eapply (transitive G _ (s 6));[get T|get T]]|apply zero]].
   + eapply (app_kept G p (pass p)(s 0)(s 1)(s 2)(s 4)(s 6)(s 3)(s 5)(s 10));first [exact M|exact A|exact P|exact S|exact hd|apply room;cbn;lia|eapply imp_elim;[exact a|exact D0]|eapply imp_elim;[exact b|exact D0]].
Qed.

Definition local G p (M:derives G (model_at p))(P:derives G (tables(pass p)))(S:derives G (Le(cap(p 0))(pass p 0))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h F ed en et el eg eh T D I O;apply imp_intro.
 match goal with |-derives (?J::?C) _=>set (K:=J::C);pose proof (here C J) as e end.
 assert (D0:derives K (Eq(s 0) Zero)) by (eapply transitivity;[apply under;exact ed|exact e]).
 assert (dl:data K k p s) by (destruct k as [[]|[]|[]];try (apply under;exact D);destruct D as [x y];split;apply under;assumption).
 assert (il:ArithmeticRankedOccurrenceInduction.mapped K motive k p s) by (destruct k as [[]|[]|[]];try exact tt;destruct I as [x y];split;apply under;assumption).
 assert (V:derives K (entry p (s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))) by (eapply ArithmeticFactTransport.transport;[|apply under;exact O];repeat first [split|exact tt|apply symmetry,under;assumption]).
 pose proof (build K p k s (under _ _ _ M)(under _ _ _ P)(under _ _ _ S) (fun i v=>under _ _ _ (F i v)) D0 (under _ _ _ T) dl il V) as done.
 eapply ArithmeticFactTransport.transport;[|exact done];repeat first [split|exact tt|apply under;assumption].
Defined.
Theorem diagonal G p n t l g h (M:derives G (model_at p))(P:derives G (tables(pass p)))(S:derives G (Le(cap(p 0))(pass p 0)))
 (O:derives G (entry p Zero n t l g h)):derives G (seen(pass p)n t l t l).
Proof.
 eapply imp_elim;[|apply eq_reflexivity];eapply (ArithmeticRankedOccurrenceInduction.run G motive p Zero n t l g h);[exact M| |exact O].
 intros K f mv;apply local;[exact (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv M)|pose proof (mv _ P) as pp;unfold tables in pp;rewrite ArithmeticLiftedPassProgram.model_ren in pp;exact pp|pose proof (mv _ S) as ss;unfold cap,query in ss;cbn [rename_formula] in ss;rewrite ArithmeticCallSyntax.invoke_rename in ss;exact ss].
Qed.
End ArithmeticZeroCapStationary.
Print Assumptions ArithmeticZeroCapStationary.diagonal.
