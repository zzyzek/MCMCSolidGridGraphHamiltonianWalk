CC     ?= gcc
CFLAGS ?= -O2 -Wall -Wextra -std=c99

all: sg_mcmc libsg_mcmc.a

hpst.o: hpst.c hpst.h
	$(CC) $(CFLAGS) -c hpst.c -o hpst.o

sg_mcmc.o: sg_mcmc.c sg_mcmc.h hpst.h
	$(CC) $(CFLAGS) -c sg_mcmc.c -o sg_mcmc.o

libsg_mcmc.a: sg_mcmc.o hpst.o
	ar rcs libsg_mcmc.a sg_mcmc.o hpst.o

sg_mcmc: cli.c sg_mcmc.o hpst.o sg_mcmc.h
	$(CC) $(CFLAGS) cli.c sg_mcmc.o hpst.o -o sg_mcmc -lm

clean:
	rm -f sg_mcmc sg_mcmc.o hpst.o libsg_mcmc.a
