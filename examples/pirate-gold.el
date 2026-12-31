;;; pirate-gold.el --- The pirate game: three pirates divide gold -*- lexical-binding: t; -*-

;; The pirate game (海盗分金), in its three-pirate case.  Three pirates
;; A, B and C, in that order, divide 100 gold coins.  A proposal passes
;; only with a strict majority of the votes of the pirates still alive;
;; if it fails, the proposer is put to death and the next pirate
;; proposes.  The same backward induction extends to more pirates.
;;
;; Each pirate first wants to survive, then wants as much gold as
;; possible, and rejects a proposal when both survival and gold are the
;; same.  The last clause is the usual "prefer to put the proposer to
;; death" tie-break.  We model the backward induction for three pirates:
;;
;; - With B and C left, C rejects every proposal: rejecting kills B and
;;   leaves C with all 100 coins.  Strict majority needs both votes, so
;;   B's proposal never passes and B is put to death.
;; - Therefore, when A proposes, B's alternative to accepting is death.
;;   B votes yes for any offer, even zero, because survival comes first.
;;   C still votes no, but A and B are already a strict majority of 3.
;; - Hence every valid division passes.  A maximizes their share by
;;   proposing (100, 0, 0); this is the unique proposal that gives A
;;   all 100 coins.

(require 'tel)

(defun pirate-vote-yes-p (yes-alive yes-gold no-alive no-gold)
  "Return whether a player votes yes, comparing taking and rejecting a proposal.
YES-ALIVE and YES-GOLD are her outcome if the proposal passes; NO-ALIVE
and NO-GOLD are her outcome if it fails.  Survival comes first, then
gold, and a tie rejects the proposal."
  (and yes-alive
       (or (not no-alive)
           (> yes-gold no-gold))))
(tel-declare pirate-vote-yes-p
  ((yes-alive bool) (yes-gold nat) (no-alive bool) (no-gold nat))
  :returns bool)

;;;; The two-player subgame: B proposes, C votes

(defun two-player-yes-votes (b c)
  "Return the number of yes votes when B offers B and C gold to C."
  (+ (if (pirate-vote-yes-p t b nil 0) 1 0)
     (if (pirate-vote-yes-p t c t 100) 1 0)))
(tel-declare two-player-yes-votes ((b nat) (c nat)) :returns nat)

(defun two-player-passes-p (b c)
  "Return whether B's proposal of B and C gold passes the strict majority rule."
  (and (= (+ b c) 100)
       (> (* 2 (two-player-yes-votes b c)) 2)))
(tel-declare two-player-passes-p ((b nat) (c nat)) :returns bool)

(defun two-player-b-survives-p (b c)
  "Return whether B survives her proposal of B and C gold."
  (two-player-passes-p b c))
(tel-declare two-player-b-survives-p ((b nat) (c nat)) :returns bool)

(defun two-player-b-gold (b c)
  "Return B's gold after her proposal of B and C gold."
  (if (two-player-passes-p b c) b 0))
(tel-declare two-player-b-gold ((b nat) (c nat)) :returns nat)

(defun two-player-c-gold (b c)
  "Return C's gold after B's proposal of B and C gold."
  (if (two-player-passes-p b c) c 100))
(tel-declare two-player-c-gold ((b nat) (c nat)) :returns nat)

;;;; The three-player game: A proposes, B and C vote

(defun three-player-yes-votes (a b c)
  "Return the number of yes votes on A's proposal of A, B and C gold.
If A is rejected, B proposes next and, as the two-player subgame shows,
B dies while C gets 100.  Thus B compares survival with death, while C
compares C's offer with surviving to receive 100."
  (+ (if (pirate-vote-yes-p t a nil 0) 1 0)
     (+ (if (pirate-vote-yes-p t b nil 0) 1 0)
        (if (pirate-vote-yes-p t c t 100) 1 0))))
(tel-declare three-player-yes-votes ((a nat) (b nat) (c nat)) :returns nat)

(defun three-player-passes-p (a b c)
  "Return whether A's proposal of A, B and C gold passes."
  (and (= (+ a (+ b c)) 100)
       (> (* 2 (three-player-yes-votes a b c)) 3)))
(tel-declare three-player-passes-p ((a nat) (b nat) (c nat)) :returns bool)

(defun three-player-a-survives-p (a b c)
  "Return whether A survives her proposal of A, B and C gold."
  (three-player-passes-p a b c))
(tel-declare three-player-a-survives-p ((a nat) (b nat) (c nat)) :returns bool)

(defun three-player-b-survives-p (a b c)
  "Return whether B survives A's proposal of A, B and C gold."
  (three-player-passes-p a b c))
(tel-declare three-player-b-survives-p ((a nat) (b nat) (c nat)) :returns bool)

(defun three-player-c-survives-p (a b c)
  "Return whether C survives A's proposal of A, B and C gold."
  t)
(tel-declare three-player-c-survives-p ((a nat) (b nat) (c nat)) :returns bool)

(defun three-player-a-gold (a b c)
  "Return A's gold after her proposal of A, B and C gold."
  (if (three-player-passes-p a b c) a 0))
(tel-declare three-player-a-gold ((a nat) (b nat) (c nat)) :returns nat)

(defun three-player-b-gold (a b c)
  "Return B's gold after A's proposal of A, B and C gold."
  (if (three-player-passes-p a b c) b 0))
(tel-declare three-player-b-gold ((a nat) (b nat) (c nat)) :returns nat)

(defun three-player-c-gold (a b c)
  "Return C's gold after A's proposal of A, B and C gold."
  (if (three-player-passes-p a b c) c 100))
(tel-declare three-player-c-gold ((a nat) (b nat) (c nat)) :returns nat)

;;;; Preferences

(tel-theorem survival-beats-gold ((gold nat) (other-gold nat))
  :prop (pirate-vote-yes-p t gold nil other-gold)
  :by (simp pirate-vote-yes-p))

(tel-theorem more-gold-wins ((gold nat) (other-gold nat))
  :prop (implies (> gold other-gold)
                 :then (pirate-vote-yes-p t gold t other-gold))
  :by ((intro h) (simp pirate-vote-yes-p) (omega)))

(tel-theorem equal-gold-rejects ((gold nat))
  :prop (not (pirate-vote-yes-p t gold t gold))
  :by (simp pirate-vote-yes-p))

;;;; The two-player subgame

(tel-theorem two-player-yes-votes-is-one ((b nat) (c nat))
  :prop (implies (= (+ b c) 100)
                 :then (= (two-player-yes-votes b c) 1))
  :by ((intro h)
       (simp two-player-yes-votes pirate-vote-yes-p)
       (have cle (<= c 100) :by (omega))
       (have ngt (not (> c 100)) :by (omega))
       (simp ngt)
       (omega)))

(tel-theorem two-player-no-proposal-passes ((b nat) (c nat))
  :prop (not (two-player-passes-p b c))
  :by ((intro h)
       (simp two-player-passes-p :at h)
       (obtain (sum votes) :from h)
       (have one (= (two-player-yes-votes b c) 1)
             :by (exact (two-player-yes-votes-is-one b c sum)))
       (rw one :at votes)
       (omega)))

(tel-theorem two-player-outcome ((b nat) (c nat))
  :prop (implies (= (+ b c) 100)
                 :then (and (not (two-player-b-survives-p b c))
                            (= (two-player-b-gold b c) 0)
                            (= (two-player-c-gold b c) 100)))
  :by ((intro h)
       (have no :from (two-player-no-proposal-passes b c))
       (simp two-player-b-survives-p two-player-b-gold two-player-c-gold)
       (grind)))

;;;; The three-player game

(tel-theorem b-votes-for-survival ((b nat))
  :prop (pirate-vote-yes-p t b nil 0)
  :by (simp pirate-vote-yes-p))

(tel-theorem c-rejects-valid-offers ((c nat))
  :prop (implies (<= c 100)
                 :then (not (pirate-vote-yes-p t c t 100)))
  :by ((intro h) (simp pirate-vote-yes-p) (omega)))

(tel-theorem three-player-yes-votes-is-two ((a nat) (b nat) (c nat))
  :prop (implies (= (+ a (+ b c)) 100)
                 :then (= (three-player-yes-votes a b c) 2))
  :by ((intro h)
       (simp three-player-yes-votes pirate-vote-yes-p)
       (have cle (<= c 100) :by (omega))
       (have ngt (not (> c 100)) :by (omega))
       (simp ngt)))

(tel-theorem three-player-valid-proposal-passes ((a nat) (b nat) (c nat))
  :prop (implies (= (+ a (+ b c)) 100)
                 :then (three-player-passes-p a b c))
  :by ((intro h)
       (simp three-player-passes-p)
       (have two (= (three-player-yes-votes a b c) 2)
             :by (exact (three-player-yes-votes-is-two a b c h)))
       (rw two)
       (omega)))

(tel-theorem three-player-a-at-most-all ((a nat) (b nat) (c nat))
  :prop (implies (three-player-passes-p a b c) :then (<= a 100))
  :by ((intro h)
       (simp three-player-passes-p :at h)
       (obtain (sum votes) :from h)
       (omega)))

(tel-theorem three-player-unique-optimal ((a nat) (b nat) (c nat))
  :prop (implies (three-player-passes-p a b c) (= a 100)
                 :then (and (= b 0) (= c 0)))
  :by ((intro h eq)
       (simp three-player-passes-p :at h)
       (obtain (sum votes) :from h)
       (omega)))

(tel-theorem three-player-solution ()
  :prop (and (three-player-passes-p 100 0 0)
             (three-player-a-survives-p 100 0 0)
             (three-player-b-survives-p 100 0 0)
             (three-player-c-survives-p 100 0 0)
             (= (three-player-a-gold 100 0 0) 100)
             (= (three-player-b-gold 100 0 0) 0)
             (= (three-player-c-gold 100 0 0) 0))
  :by (decide))

;;; pirate-gold.el ends here
