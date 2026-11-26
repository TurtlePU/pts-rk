(** A typed decoration includes all binder children in their literal local
    contexts. Application evidence contains the original normalized PTS
    typing and uses exactly the recorded marks of its two children. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
 ArithmeticPositiveSyntax ArithmeticArgumentPruning ArithmeticOffsetContextData ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedVariable
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticSelectedStampWitness ArithmeticApplicationGradeDecoration ArithmeticNormalizedApplicationOrigin ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedApplication ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedSelectedTypedMark.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticPositiveSyntax.ArithmeticPositiveSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data.
Local Abbreviation symbol:=ArithmeticFusedSelectedApplication.label. Local Abbreviation annmark:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=(binary TApp). Local Abbreviation xt:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Inductive kind:=Leaf (var:bool)|Binder(lam:bool)|Application.
Definition key n D t T l:=invoke Context[n;D;t;T;l].
Definition width:=ArithmeticFusedSelectedSpineSyntax.width.
Definition size X:=let V:=width X in key V V V V V.
Definition row X Z n D t T l:=ArithmeticCheckerFacts.fact Z(Succ(size X))Context[n;D;t;T;l].
Definition term0 r (s:fs):=match r with Leaf var=>unary(if var then TVar else TSort)(s 0)
 |Binder lam=>binary(if lam then TLam else TPi)(s 0)(s 1)|Application=>app(s 0)(s 1)end.
Definition mark r (s:fs):=match r with Leaf _=>s 1|Binder lam=>annmark(if lam then s 6 else Zero)(s 5)(s 7)(s 8)|Application=>symbol(data s)end.
Definition name r (s:fs):=key(s 17)(s 18)(term0 r s)(s 2)(mark r s).
(** The source typing rule also determines the exact grade on the body
    entry. Store it at the same mark selected for every descendant. *)
Definition calibration X n D A t T W r c j h:=
 And(Eq T(binary TPi A W))(And(sorted(obs X)(Succ n)(xt D A)W c j)
 (ArithmeticRankStampWitness.entry(obs X)(ranks X)(Succ n)t r j h)).
Definition binder_header X lam (s:fs):=let n:=s 17 in let D:=s 18 in let x:=s 0 in let y:=s 1 in
 And(ty(obs X)n D(term0(Binder lam)s)(s 2))(And(sorted(obs X)n D x(s 3)(s 5))(ty(obs X)(Succ n)(xt D x)y(s 4))).
Definition header X r (s:fs):=let n:=s 17 in let D:=s 18 in let x:=s 0 in let y:=s 1 in
 match r with Leaf _=>ty(obs X)n D(term0 r s)(s 2)
 |Binder false=>binder_header X false s
 |Binder true=>And(binder_header X true s)(calibration X n D x y(s 2)(s 4)(s 8)(s 9)(s 10)(s 11))
 |Application=>original X n D x y(s 2)(data s)end.
Definition children r (s:fs):=let n:=s 17 in let D:=s 18 in match r with
 |Leaf _=>Guard(Eq Zero Zero)
 |Binder _=>Both(Reference(key n D(s 0)(sort(s 3))(s 7)))(Reference(key(Succ n)(xt D(s 0))(s 1)(s 4)(s 8)))
 |Application=>Both(Reference(key n D(s 0)(binary TPi(data s 0)(data s 1))(data s 10)))(Reference(key n D(s 1)(data s 0)(data s 12)))end.
Definition clause X r k s:=Both(Guard(And(Eq k(name r s))(header X r s)))(children r s).
Lemma key_ren n D t T l f:rn f(key n D t T l)=key(rn f n)(rn f D)(rn f t)(rn f T)(rn f l).
Proof. apply ArithmeticCallSyntax.invoke_rename. Qed.
Lemma key_sub n D t T l f:st f(key n D t T l)=key(st f n)(st f D)(st f t)(st f T)(st f l).
Proof. apply ArithmeticCallSyntax.invoke_subst. Qed.
Lemma term_ren r s f:rn f(term0 r s)=term0 r(rr f s).
Proof. destruct r as [[]|[]|];first[apply ArithmeticArgumentPruning.unary_rename|apply ArithmeticBinaryConstructors.binary_rename]. Qed.
Lemma term_sub r s f:st f(term0 r s)=term0 r(ss f s).
Proof. destruct r as [[]|[]|];first[apply ArithmeticTypedVariable.unary_subst|apply ArithmeticOffsetContextData.binary_subst]. Qed.
Lemma mark_ren r s f:rn f(mark r s)=mark r(rr f s).
Proof. destruct r as [[]|[]|];cbn [mark];first[reflexivity|apply ArithmeticFusedSelectedSpineSyntax.label_ren|unfold annmark;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity]. Qed.
Lemma mark_sub r s f:st f(mark r s)=mark r(ss f s).
Proof. destruct r as [[]|[]|];cbn [mark];first[reflexivity|apply ArithmeticFusedSelectedSpineSyntax.label_sub|unfold annmark;rewrite !ArithmeticCallSyntax.pair_subst;reflexivity]. Qed.
Lemma header_ren X r s f:rename_formula f(header X r s)=header(ren f X)r(rr f s).
Proof. destruct r as [v|[]|];cbn [header binder_header calibration rename_formula];unfold ArithmeticRankStampWitness.entry;rewrite ?ArithmeticRankedRedexProgram.fact_rename,?ArithmeticTypedEnvironmentSyntax.typing_rename,?ArithmeticWorkerBodyLabelledLambda.sorted_rename,
 ?ArithmeticBinaryConstructors.binary_rename,?term_ren,?ArithmeticOriginalApplicationOccurrences.origin_ren;reflexivity. Qed.
Lemma header_sub X r s f:subst_formula f(header X r s)=header(sub f X)r(ss f s).
Proof. destruct r as [v|[]|];unfold header,binder_header,calibration,sorted,ArithmeticRankStampWitness.entry,ArithmeticWorkerBodyLabelledLambda.number;cbn [subst_formula];rewrite ?ArithmeticRankedRedexProgram.fact_subst, ?ArithmeticTypedEnvironmentSyntax.typing_subst,?ArithmeticCheckerFacts.fact_subst,
 ?ArithmeticOffsetContextData.binary_subst,?ArithmeticTypedVariable.unary_subst,?term_sub,?ArithmeticFusedSelectedSpineSyntax.orig_sub;reflexivity. Qed.
Lemma clause_ren X r k s f:rename f(clause X r k s)=clause(ren f X)r(rn f k)(rr f s).
Proof. unfold clause,name;cbn [rename rename_formula];rewrite key_ren,mark_ren,term_ren,header_ren;f_equal;destruct r;cbn [children rename rename_formula];rewrite ?key_ren,?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma clause_sub X r k s f:substitute f(clause X r k s)=clause(sub f X)r(st f k)(ss f s).
Proof. unfold clause,name;cbn [substitute subst_formula];rewrite key_sub,mark_sub,term_sub,header_sub;f_equal;destruct r;cbn [children substitute subst_formula];rewrite ?key_sub,?ArithmeticOffsetContextData.binary_subst,?ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma original_ext X n D t x T s z (E:forall j,j<19->s j=z j):original X n D t x T(data s)=original X n D t x T(data z).
Proof. unfold original,ArithmeticApplicationGradeDecoration.typed,ArithmeticApplicationGradeDecoration.marked,ArithmeticNormalizedApplicationOrigin.parts,data;
 repeat rewrite E by lia;reflexivity. Qed.
Lemma clause_ext X r k s z(E:forall j,j<19->s j=z j):clause X r k s=clause X r k z.
Proof. unfold clause,name,term0,mark,header,children;destruct r as [v|[]|];unfold binder_header,calibration;rewrite ?(original_ext _ _ _ _ _ _ s z E);unfold term0,symbol,data;repeat rewrite E by lia;reflexivity. Qed.
Lemma bound X r k s:bounded_expression(clause X r k s).
Proof. destruct r as [v|[]|];unfold clause,header,binder_header,calibration,children,sorted;repeat first[apply ArithmeticFusedSelectedSpineSyntax.orig_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Lemma size_ren X f:rn f(size X)=size(ren f X).
Proof. unfold size;rewrite key_ren;reflexivity. Qed.
Lemma row_ren X Z n D t T l f:rename_formula f(row X Z n D t T l)=row(ren f X)(rn f Z)(rn f n)(rn f D)(rn f t)(rn f T)(rn f l).
Proof. unfold row;rewrite ArithmeticCheckerFacts.fact_rename;cbn [List.map rename_term];rewrite size_ren;reflexivity. Qed.
Lemma row_sub X Z n D t T l f:subst_formula f(row X Z n D t T l)=row(sub f X)(st f Z)(st f n)(st f D)(st f t)(st f T)(st f l).
Proof. unfold row,size;rewrite ArithmeticCheckerFacts.fact_subst;cbn [List.map subst_term];rewrite key_sub;reflexivity. Qed.
End ArithmeticFusedSelectedTypedMark.
Print Assumptions ArithmeticFusedSelectedTypedMark.clause_sub.
